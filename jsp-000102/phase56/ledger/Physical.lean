import Std

namespace Row353

abbrev Graph := Nat → Bool
abbrev Face := Nat × Nat × Nat × Nat

def support : List Nat := [6,14,38,515,516,521,523,524,543,586,589,591,650,653,655]
def privateEdges : List Nat := [6,14,38,515,516,521,543,586,589,591,650,653,655]
def switched (e : Nat) : Bool := support.contains e
def source (g : Graph) (e : Nat) : Bool := xor (g e) (switched e)
def unionGraph (g : Graph) (e : Nat) : Bool := g e || switched e
def sides (f : Face) : List Nat := [f.1,f.2.1,f.2.2.1,f.2.2.2]
def full (g : Graph) (f : Face) : Bool := (sides f).all g
def empty (g : Graph) (f : Face) : Bool := (sides f).all (fun e => !(g e))
def odd (g : Graph) (f : Face) : Bool := xor (xor (g f.1) (g f.2.1)) (xor (g f.2.2.1) (g f.2.2.2))
def faces : List Face := (List.range 8).flatMap fun i =>
  (List.range i).flatMap fun j => (List.range 256).filterMap fun x =>
    if x.testBit i || x.testBit j then none
    else some (8*x+i, 8*x+j, 8*(x+2^i)+j, 8*(x+2^j)+i)

def pairs : List Nat → List (Nat×Nat)
  | [a,b] => [(a,b)]
  | _ => []

def touched (f : Face) := (sides f).filter switched
def pairList := faces.flatMap fun f => pairs (touched f)
def cut (g : Graph) (e : Nat×Nat) := xor (g e.1) (g e.2)
def total {α : Type} (l : List α) (p : α → Bool) : Nat := (l.map (fun a => (p a).toNat)).sum
def deaths (g : Graph) := support.filter (fun e => !(g e))
def privateDeaths (g : Graph) := privateEdges.filter (fun e => !(g e))

set_option maxRecDepth 200000
set_option maxHeartbeats 5000000

theorem size : faces.length=1792 := by decide +kernel
theorem geometryTable : faces.all (fun f => decide ((touched f).length≤2) &&
    (!(odd switched f) || (sides f).any (fun e => privateEdges.contains e)))=true := by decide +kernel

private theorem odd_not_full (g : Graph) (f : Face) (h : odd g f=true) :
    ∃ e∈sides f, g e=false := by
  cases A : g f.1
  · exact ⟨_,by simp [sides],A⟩
  cases B : g f.2.1
  · exact ⟨_,by simp [sides],B⟩
  cases C : g f.2.2.1
  · exact ⟨_,by simp [sides],C⟩
  cases D : g f.2.2.2
  · exact ⟨_,by simp [sides],D⟩
  simp [odd,A,B,C,D] at h

private theorem pair_cut (g : Graph) (l : List Nat) (h : l.length≤2)
    (a : ∃e∈l,g e=true) (b : ∃e∈l,g e=false) :
    1≤total (pairs l) (cut g) := by
  cases l with
  | nil => simp at a
  | cons x xs =>
    cases xs with
    | nil => simp at a b; simp [a] at b
    | cons y ys =>
      have hy : ys=[] := by simpa using h
      subst ys
      simp at a b
      cases hx : g x <;> cases hy : g y <;> simp_all [pairs,cut,total]

private theorem full_unit (g : Graph) (f : Face) (hf : f∈faces)
    (hc : full g f=false) (ho : odd (source g) f=true) :
    (full (unionGraph g) f).toNat ≤ total (pairs (touched f)) (cut g) := by
  cases hU : full (unionGraph g) f with
  | false => simp
  | true =>
    have u := List.all_eq_true.mp hU
    obtain ⟨a,ha,hs⟩ := odd_not_full (source g) f ho
    have src : g a=true ∧ switched a=true := by
      have hh := u a ha
      cases h1 : g a <;> cases h2 : switched a <;> simp_all [unionGraph,source]
    have miss : ∃b∈sides f, g b=false := by
      simpa [full] using hc
    obtain ⟨b,hb,gb⟩ := miss
    have sb : switched b=true := by simpa [unionGraph,gb] using u b hb
    have gg := (List.all_eq_true.mp geometryTable) f hf
    have len : (touched f).length≤2 := of_decide_eq_true ((show _ ∧ _ from by simpa only [Bool.and_eq_true] using gg)).1
    exact pair_cut g _ len ⟨a,List.mem_filter.mpr ⟨ha,src.2⟩,src.1⟩
                           ⟨b,List.mem_filter.mpr ⟨hb,sb⟩,gb⟩

private theorem sum_join (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

private theorem tally_flat {α β : Type} (l : List α) (F : α → List β)
    (p : α → Bool) (q : β → Bool)
    (h : ∀x∈l,(p x).toNat ≤ total (F x) q) :
    total l p ≤ total (l.flatMap F) q := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    simpa [total,sum_join] using Nat.add_le_add hx hr

theorem full_bound (g : Graph) (hc : ∀f∈faces,full g f=false)
    (ho : ∀f∈faces,odd (source g) f=true) :
    total faces (full (unionGraph g)) ≤ total pairList (cut g) :=
  tally_flat faces _ _ _ (fun f hf => full_unit g f hf (hc f hf) (ho f hf))

theorem empty_coverage (g : Graph) (ho : ∀ f∈faces, odd (source g) f=true) :
    ∀ f∈faces,empty g f=true → ∃e∈privateDeaths g,e∈sides f := by
  intro f hf he
  have em := List.all_eq_true.mp he
  have h0 : ∀e∈sides f,g e=false := fun e h => by simpa using em e h
  have A := h0 f.1 (by simp [sides]); have B := h0 f.2.1 (by simp [sides])
  have C := h0 f.2.2.1 (by simp [sides]); have D := h0 f.2.2.2 (by simp [sides])
  have hs : odd switched f=true := by simpa [odd,source,A,B,C,D] using ho f hf
  have gg := (List.all_eq_true.mp geometryTable) f hf
  have gg' : decide ((touched f).length≤2)=true ∧
     (!(odd switched f) || (sides f).any (fun e => privateEdges.contains e))=true := by
    simpa only [Bool.and_eq_true] using gg
  have hit : (sides f).any (fun e => privateEdges.contains e)=true := by simpa only [hs,Bool.not_true,Bool.false_or] using gg'.2
  obtain ⟨e,mem,pr⟩ := List.any_eq_true.mp hit
  exact ⟨e,List.mem_filter.mpr ⟨by simpa using pr,by simp [h0 e mem]⟩,mem⟩

end Row353
