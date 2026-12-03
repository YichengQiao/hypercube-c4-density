import Std
namespace Parity88

/-- Parities of edits and of deletions in two disjoint blocks, at a square. -/
structure Entry where
  odd : Bool
  left : Bool
  right : Bool
  touched : Bool

def cost (f : Entry) : Nat :=
  (f.touched && (xor f.odd (xor f.left f.right))).toNat
def leftCost (f : Entry) : Nat := (!f.odd && f.left).toNat
def rightCost (f : Entry) : Nat := (!f.odd && f.right).toNat
def tripleCost (f : Entry) : Nat := f.odd.toNat

theorem perFace (f : Entry) :
    cost f ≤ tripleCost f + leftCost f + rightCost f := by
  obtain ⟨a,b,c,d⟩ := f
  revert a b c d
  decide +kernel

def count (F : List Entry) (h : Entry → Nat) := (F.map h).sum

theorem total (F : List Entry) :
    count F cost ≤ count F tripleCost + count F leftCost + count F rightCost := by
  induction F with
  | nil => simp [count]
  | cons x xs ih =>
    have h := perFace x
    simp only [count, List.map_cons, List.sum_cons] at *
    omega

/-- Bound on the lower block's net cost given the higher block. -/
theorem admissible (F : List Entry) (l r : Nat)
    (h : 1 + 3*(l+r) ≤ count F cost) :
    1 - (count F tripleCost : Int) - ((count F rightCost : Int) - 3*r) ≤
      (count F leftCost : Int) - 3*l := by
  have := total F
  omega

/-- Shared-square correction for inserting two new exterior edits.
    A square that is already odd gives the opposite sign. -/
theorem twoEdits (x a b : Bool) :
    (xor x (xor a b)).toNat + 2*((x&&a).toNat+(x&&b).toNat+(a&&b).toNat) =
       x.toNat + a.toNat + b.toNat + 4*(x&&a&&b).toNat := by
  revert x a b
  decide +kernel

#print axioms admissible
#print axioms twoEdits
end Parity88
