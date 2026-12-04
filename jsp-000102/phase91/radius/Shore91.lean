import Flat89
namespace Shore91
open Flat89

private theorem split (es:List Nat) (a r:Word) :
    count es (common a r)+count es (outside a r)=count es a := by
  induction es with
  | nil => simp [count]
  | cons i xs ih =>
    have h : (common a r i).toNat+(outside a r i).toNat=(a i).toNat := by
      unfold common outside
      cases a i <;> cases r i <;> rfl
    simp only [count,List.map_cons,List.sum_cons] at *
    omega

/-- For a nonempty subset of a minimum vertical shore, a neutral
horizontal cut would preserve horizontal optimality and reduce
the number of vertical edits. -/
theorem strict (es:List Nat) (a cut:Word) (s removed:Nat)
    (nonempty:0<removed) (sub:removed≤s)
    (opt:count es a ≤ count es (flip a cut))
    (least:count es a = count es (flip a cut) → s≤s-removed) :
    2*count es (common a cut) < count es cut := by
  have := split es a cut
  have := copy es a cut
  omega

/-- Required shore hits in the only (34,9) seed group. -/
theorem five (es:List Nat) (a b cut:Word)
    (na:count es a=6) (nb:count es b=9)
    (nc:20≤count es cut)
    (v:count es (flip b (flip a cut))=7) :
    5≤count es (common a cut) := by
  have := copy es b (flip a cut)
  have := split es a cut
  have := copy es a cut
  omega

#print axioms strict
#print axioms five
end Shore91
