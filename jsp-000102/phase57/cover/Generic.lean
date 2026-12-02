import Density
/-! A mark denotes a switch that can hit an empty face. The hypotheses concerning
    the finite switch graph are computable from actual Q8 face and edge lists. -/
namespace Cover57
open Row353
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def repair (w g : Graph) (e : Nat) := xor (g e) (w e)
def enlarge (w g : Graph) (e : Nat) := g e || w e
def touch (w : Graph) (f : Face) := (sides f).filter w
def links (w : Graph) := faces.flatMap fun f => pairs (touch w f)
def supportOf (w : Graph) := physicalEdges.filter w
def Syndrome (w g : Graph) := ∀f∈faces, (!(odd g f))=odd w f
def Geom (w : Graph) (p : List Nat) := faces.all (fun f =>
  decide ((touch w f).length≤2) && (!(odd w f) || (sides f).any (fun e=>p.contains e)))=true

private theorem distribute : ∀ a b c d i j k l : Bool,
    xor (xor (xor a i) (xor b j)) (xor (xor c k) (xor d l)) =
    xor (xor (xor a b) (xor c d)) (xor (xor i j) (xor k l)) := by decide +kernel

theorem source_odd_iff (w g : Graph) :
    Syndrome w g ↔ ∀ f∈faces, odd (repair w g) f=true := by
  have h (f : Face) : odd (repair w g) f=xor (odd g f) (odd w f) := by
    exact distribute _ _ _ _ _ _ _ _
  constructor
  · intro hs f hf
    rw [h,←hs f hf]
    cases odd g f <;> rfl
  · intro hs f hf
    have a := hs f hf
    rw [h] at a
    cases hg : odd g f <;> cases ht : odd w f <;> simp_all


private theorem count_join (w g : Graph) (es : List Nat) :
    total es (enlarge w g) = total es g + ((es.filter w).filter (fun e => !(g e))).length := by
  induction es with
  | nil => simp [total]
  | cons a t ih =>
    cases ha : g a <;> cases hs : w a <;>
      simp only [total,List.map_cons,List.sum_cons,enlarge,List.filter_cons,ha,hs,
        Bool.false_or,Bool.true_or,ite_true,ite_false,Bool.false_eq_true,Bool.not_true,
        Bool.not_false,List.length_cons,Bool.toNat_false,Bool.toNat_true] at * <;> omega

theorem filterTotal (g : Graph) (es : List Nat) :
    (es.filter fun e => !(g e)).length = total es (fun e => !(g e)) := by
  induction es with
  | nil => simp [total]
  | cons a t ih => cases ha : g a <;> simp [List.filter,ha,total] at * <;> omega


theorem nonempty_union (w g : Graph) (ho : ∀ f∈faces, odd (repair w g) f=true) :
    ∀ f∈faces, ∃e∈sides f,enlarge w g e=true := by
  intro f hf
  have h := ho f hf
  have ex : ∃e∈sides f,repair w g e=true := by
    cases a : repair w g f.1
    · cases b : repair w g f.2.1
      · cases c : repair w g f.2.2.1
        · cases d : repair w g f.2.2.2
          · simp [odd,a,b,c,d] at h
          · exact ⟨_,by simp [sides],d⟩
        · exact ⟨_,by simp [sides],c⟩
      · exact ⟨_,by simp [sides],b⟩
    · exact ⟨_,by simp [sides],a⟩
  obtain ⟨e,he,yes⟩ := ex
  exact ⟨e,he,by cases a : g e <;> cases b : w e <;> simp_all [repair,enlarge]⟩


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

private theorem full_unit (w g : Graph) (p : List Nat) (hm : Geom w p) (f : Face) (hf : f∈faces)
    (hc : full g f=false) (ho : odd (repair w g) f=true) :
    (full (enlarge w g) f).toNat ≤ total (pairs (touch w f)) (cut g) := by
  cases hU : full (enlarge w g) f with
  | false => simp
  | true =>
    have u := List.all_eq_true.mp hU
    obtain ⟨a,ha,hs⟩ := odd_not_full (repair w g) f ho
    have src : g a=true ∧ w a=true := by
      have hh := u a ha
      cases h1 : g a <;> cases h2 : w a <;> simp_all [enlarge,repair]
    have miss : ∃b∈sides f, g b=false := by
      simpa [full] using hc
    obtain ⟨b,hb,gb⟩ := miss
    have sb : w b=true := by simpa [enlarge,gb] using u b hb
    have gg := (List.all_eq_true.mp hm) f hf
    have len : (touch w f).length≤2 := of_decide_eq_true ((show _ ∧ _ from by simpa only [Bool.and_eq_true] using gg)).1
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


theorem empty_coverage (w g : Graph) (p : List Nat) (hm : Geom w p) (ho : ∀ f∈faces, odd (repair w g) f=true) :
    ∀ f∈faces,empty g f=true → ∃e∈(p.filter fun e => !(g e)),e∈sides f := by
  intro f hf he
  have em := List.all_eq_true.mp he
  have h0 : ∀e∈sides f,g e=false := fun e h => by simpa using em e h
  have A := h0 f.1 (by simp [sides]); have B := h0 f.2.1 (by simp [sides])
  have C := h0 f.2.2.1 (by simp [sides]); have D := h0 f.2.2.2 (by simp [sides])
  have hs : odd w f=true := by simpa [odd,repair,A,B,C,D] using ho f hf
  have gg := (List.all_eq_true.mp hm) f hf
  have gg' : decide ((touch w f).length≤2)=true ∧
     (!(odd w f) || (sides f).any (fun e => p.contains e))=true := by
    simpa only [Bool.and_eq_true] using gg
  have hit : (sides f).any (fun e => p.contains e)=true := by simpa only [hs,Bool.not_true,Bool.false_or] using gg'.2
  obtain ⟨e,mem,pr⟩ := List.any_eq_true.mp hit
  exact ⟨e,List.mem_filter.mpr ⟨by simpa using pr,by simp [h0 e mem]⟩,mem⟩


private theorem full_eq (g : Graph) (q : Face) : (full g q).toNat = Wedge56.full g q := by
  rcases q with ⟨a,b,c,d⟩
  cases ha : g a <;> cases hb : g b <;> cases hc : g c <;> cases hd : g d <;>
    simp [full,sides,Wedge56.full,ha,hb,hc,hd]

private theorem wedged (g : Graph) (h : ∀ f∈faces, ∃e∈sides f,g e=true) :
    3*edgeCount g ≤ 2048+total faces (full g) := by
  have hn : ∀ f∈Wedge56.faces,0<Wedge56.occupancy g f := by
    intro q hq
    have hit := h q hq
    rcases q with ⟨a,b,c,d⟩
    simp [sides] at hit
    cases ha : g a <;> cases hb : g b <;> cases hc : g c <;> cases hd : g d <;>
      simp_all [Wedge56.occupancy,Wedge56.boundary,Wedge56.total]
  have w := Wedge56.bound g hn
  have eq : (fun f => (full g f).toNat)=Wedge56.full g := funext (full_eq g)
  change 3*edgeCount g≤2048+(faces.map (Wedge56.full g)).sum at w
  simpa only [total,eq] using w


theorem smallCover (w : Graph) (p : List Nat) (hm : Geom w p)
    (hp : ∀g : Graph,total (links w) (cut g) + 2*total p (fun e => !(g e))
                       ≤ 3*total (supportOf w) (fun e => !(g e))+10)
    (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w g) :
    (p.filter fun e => !(g e)).length≤4 ∧ HitsEmpties g (p.filter fun e => !(g e)) := by
  have ho := (source_odd_iff w g).mp hs
  have fullUpper := tally_flat faces (fun f=>pairs (touch w f)) (full (enlarge w g)) (cut g)
    (fun f hf => full_unit w g p hm f hf (hc f hf) (ho f hf))
  change total faces (full (enlarge w g)) ≤ total (links w) (cut g) at fullUpper
  have hU := wedged (enlarge w g) (nonempty_union w g ho)
  have hE := count_join w g physicalEdges
  change edgeCount (enlarge w g)=edgeCount g+((supportOf w).filter (fun e=> !(g e))).length at hE
  rw [filterTotal] at hE
  have pay := hp g
  constructor
  · rw [filterTotal];omega
  · exact empty_coverage w g p hm ho

theorem exclusion (w : Graph) (p : List Nat) (valid : p.all physicalEdges.contains=true)
    (hm : Geom w p) (hp : ∀g : Graph,total (links w) (cut g) + 2*total p (fun e => !(g e))
                       ≤ 3*total (supportOf w) (fun e => !(g e))+10)
    (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w g := by
  intro hs
  obtain ⟨bound,hits⟩ := smallCover w p hm hp g hd hc hs
  apply h4 g hd hc _ _ bound hits
  intro e he
  simpa using List.all_eq_true.mp valid e (List.mem_filter.mp he).1

#print axioms Cover57.smallCover
#print axioms Cover57.exclusion

structure Priced where
  index : Nat
  switches : Graph
  marks : List Nat
  valid : marks.all physicalEdges.contains=true
  necessary : ∀ g : Graph, 683≤edgeCount g → SquareFree g → Syndrome switches g →
    (marks.filter fun e => !(g e)).length≤4 ∧ HitsEmpties g (marks.filter fun e => !(g e))

theorem orbit_exclusion (t : Priced) (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g)
    (hc : SquareFree g) {m : Nat → Nat} (hm : PhysicalRelabel m) : ¬Syndrome t.switches (pull m g) := by
  intro hs
  have hd' : 683≤edgeCount (pull m g) := (relabel_count g m hm).symm ▸ hd
  have hc' := relabel_clean g m hm hc
  have z := t.necessary _ hd' hc' hs
  apply h4 _ hd' hc' _ _ z.1 z.2
  intro e he
  simpa using List.all_eq_true.mp t.valid e (List.mem_filter.mp he).1
end Cover57

