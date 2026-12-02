import Triad59

namespace Shore19

open Triad59
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

abbrev Mask := Nat → Bool

def diff (a b : Mask) : Mask := fun e => xor (a e) (b e)
def both (a b : Mask) : Mask := fun e => a e && b e

/-- The canonical third vertex has bits 1,...,d and is separated from the
    near endpoint of the distinguished adjacent pair by distance d. -/
def far (d : Fin 5) : Fin 128 := match d.val with
  | 0 => 6 | 1 => 14 | 2 => 30 | 3 => 62 | _ => 126

def cut (d : Fin 5) : Mask := cross (star 0) (star 1) (star (far d))

theorem cutNineteen : ∀ d : Fin 5, ct edges (cut d)=19 := by decide +kernel

private theorem pairBit : ∀ x y : Bool,
    (xor x y).toNat+2*(x && y).toNat=x.toNat+y.toNat := by decide

theorem symmetricIntersection (l : List Nat) (a b : Mask) :
    ct l (diff a b)+2*ct l (both a b)=ct l a+ct l b := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have h:=pairBit (a e) (b e)
    simp only [ct,List.map_cons,List.sum_cons,diff,both] at ih ⊢
    omega

private theorem overlapRight (l : List Nat) (a b : Mask) : ct l (both a b)≤ct l b := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons e l ih =>
    have h : ((a e)&&(b e)).toNat≤(b e).toNat := by cases a e <;> cases b e <;> decide
    simp only [ct,List.map_cons,List.sum_cons,both] at ih ⊢
    omega

private theorem overlapLeft (l : List Nat) (a b : Mask) : ct l (both a b)≤ct l a := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons e l ih =>
    have h : ((a e)&&(b e)).toNat≤(a e).toNat := by cases a e <;> cases b e <;> decide
    simp only [ct,List.map_cons,List.sum_cons,both] at ih ⊢
    omega

theorem twoCases (d : Fin 5) (a b : Mask) (ha : ct edges a=4) (hb : ct edges b=8)
    (hc : ct edges (cross a b (cut d))=9) :
    let h := diff (cut d) b
    (ct edges h=11 ∧ ct edges (both (cut d) b)=8 ∧ ct edges (both a h)=3) ∨
    (ct edges h=13 ∧ ct edges (both (cut d) b)=7 ∧ ct edges (both a h)=4) := by
  let h := diff (cut d) b
  have eq : diff a h=cross a b (cut d) := by
    funext e
    change xor (a e) (xor (cut d e) (b e))=xor (a e) (xor (b e) (cut d e))
    rw [Bool.xor_comm (cut d e)]
  have p := symmetricIntersection edges (cut d) b
  have q := symmetricIntersection edges a h
  rw [eq,hc] at q
  have r := overlapRight edges (cut d) b
  have s := overlapLeft edges a h
  have c := cutNineteen d
  change ct edges h+_=_ at p
  change (ct edges h=11 ∧ _ ∧ ct edges (both a h)=3) ∨ (ct edges h=13 ∧ _ ∧ ct edges (both a h)=4)
  omega

def outside (a h : Mask) : Mask := fun e=>a e && !(h e)

private theorem splitLower (l : List Nat) (a h : Mask) :
    ct l a = ct l (both a h)+ct l (outside a h) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have z : (a e).toNat=((a e)&&(h e)).toNat+((a e)&&(!h e)).toNat := by
      cases a e <;> cases h e <;> decide
    simp only [ct,List.map_cons,List.sum_cons,both,outside] at ih ⊢
    omega

theorem lowerOutside (d : Fin 5) (a b : Mask) (ha : ct edges a=4) (hb : ct edges b=8)
    (hc : ct edges (cross a b (cut d))=9) :
    let h:=diff (cut d) b
    (ct edges h=11 ∧ ct edges (outside a h)=1) ∨
    (ct edges h=13 ∧ ct edges (outside a h)=0) := by
  have cases':=twoCases d a b ha hb hc
  have split:=splitLower edges a (diff (cut d) b)
  dsimp only at cases' ⊢
  omega

private theorem pointBound : ∀ a b c : Bool,
    a.toNat+b.toNat+c.toNat ≤ (xor a (xor b c)).toNat +
    2*((a&&b).toNat+(a&&c).toNat+(b&&c).toNat) := by decide

private theorem tripleBound (l : List Nat) (a b c : Mask) :
    ct l a+ct l b+ct l c≤ct l (cross a b c)+
        2*(ct l (both a b)+ct l (both a c)+ct l (both b c)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons e l ih =>
    have hb:=pointBound (a e) (b e) (c e)
    simp only [ct,List.map_cons,List.sum_cons,cross,both] at ih ⊢
    omega

/-- Twelve is a uniform lower bound on the syndrome of three distinct edges
    each incident with six squares, whenever no pair shares two squares. -/
theorem prefixTwelve (l : List Nat) (a b c : Mask) (ha : ct l a=6) (hb : ct l b=6)
    (hc : ct l c=6) (ab : ct l (both a b)≤1) (ac : ct l (both a c)≤1)
    (bc : ct l (both b c)≤1) : 12≤ct l (cross a b c) := by
  have h:=tripleBound l a b c
  omega

private theorem zeroOf (l : List Nat) (s : Mask) (hs : ∀x∈l,s x=false) : ct l s=0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h := hs x (by simp)
    have hl := ih (fun z hz=>hs z (by simp [hz]))
    simp only [ct,List.map_cons,List.sum_cons] at hl ⊢
    simp [h,hl]

theorem fourthMustShare (l : List Nat) (a b c d : Mask) (hp : 12≤ct l (cross a b c))
    (hd : ct l d=6) (ht : ct l (diff (cross a b c) d)=16) :
    ∃ f∈l,d f=true ∧ (a f=true ∨ b f=true ∨ c f=true) := by
  apply Classical.byContradiction
  intro h
  have z : ct l (both (cross a b c) d)=0 := by
    apply zeroOf
    intro f hf
    have no := fun p : d f=true ∧ (a f=true ∨ b f=true ∨ c f=true) => h ⟨f,hf,p⟩
    cases hx : a f <;> cases hy : b f <;> cases hz : c f <;> cases hw : d f <;>
      simp_all [both,cross]
  have eq := symmetricIntersection l (cross a b c) d
  omega

/-- Physical lower endpoint and direction; on actual seven-cube edges the
    lower endpoint is less than 128 and has zero in the selected direction. -/
abbrev E7 := Nat × Fin 7

def axesAt (e : E7) := (List.finRange 7).filter (fun k=>decide (k≠e.2))

/-- All four lower-endpoint/axis codes on the physical coordinate square
    through e and the distinct direction k. -/
def sides (e : E7) (k : Fin 7) : List E7 :=
  let x := if e.1.testBit k.val then e.1 ^^^ 2^k.val else e.1
  [e,(e.1 ^^^ 2^k.val,e.2),(x,k),(x ^^^ 2^e.2.val,k)]

private theorem powers : ∀i j : Fin 7, 2^i.val = (2:Nat)^j.val → i=j := by decide

private theorem shape (e f : E7) (different : f≠e) (k : Fin 7)
    (m : f∈sides e k) :
    (f.2=e.2 ∧ f.1=e.1 ^^^ 2^k.val) ∨ f.2=k := by
  simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with m|m|m|m
  · exact (different m).elim
  · cases m;exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (congrArg Prod.snd m)
  · exact Or.inr (congrArg Prod.snd m)

theorem uniqueTransverse (e f : E7) (different : f≠e) (s t : Fin 7)
    (hs : s≠e.2) (ht : t≠e.2) (m : f∈sides e s) (n : f∈sides e t) : s=t := by
  rcases shape e f different s m with p|p <;> rcases shape e f different t n with q|q
  · have h:=congrArg (fun x=>e.1 ^^^ x) (p.2.symm.trans q.2)
    apply powers
    simpa only [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using h
  · exact (ht (q.symm.trans p.1)).elim
  · exact (hs (p.symm.trans q.1)).elim
  · exact p.symm.trans q

theorem sixThrough (e : E7) : (axesAt e).length=6 := by
  have h : ∀i : Fin 7, ((List.finRange 7).filter (fun k=>decide (k≠i))).length=6 := by decide
  exact h e.2

private theorem short {l : List α} (n : l.Nodup) (h : ∀x∈l,∀y∈l,x=y) : l.length≤1 := by
  cases l with
  | nil => exact Nat.zero_le 1
  | cons a w =>
    cases w with
    | nil => exact Nat.le_refl 1
    | cons b tail =>
      have eq:=h a (by simp) b (by simp)
      exact ((List.nodup_cons.mp n).1 (by simp [eq])).elim

theorem sharedAtMostOne (e f : E7) (different : f≠e) :
    ((axesAt e).filter (fun k=>decide (f∈sides e k))).length ≤ 1 := by
  apply short
  · have unique : (List.finRange 7).Nodup := by decide
    exact List.filter_sublist.nodup (List.filter_sublist.nodup unique)
  · intro s hs t ht
    obtain ⟨h1,h2⟩:=List.mem_filter.mp hs
    obtain ⟨h3,h4⟩:=List.mem_filter.mp ht
    exact uniqueTransverse e f different s t (of_decide_eq_true (List.mem_filter.mp h1).2)
      (of_decide_eq_true (List.mem_filter.mp h3).2) (of_decide_eq_true h2) (of_decide_eq_true h4)

#print axioms cutNineteen
#print axioms symmetricIntersection
#print axioms twoCases
#print axioms lowerOutside
#print axioms prefixTwelve
#print axioms fourthMustShare
#print axioms sixThrough
#print axioms sharedAtMostOne

end Shore19
