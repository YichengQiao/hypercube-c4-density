import Shore81
namespace Reverse84
open Core75 Fold75 Shared78 Degree75 Project80 Columns79 Budget81 Defect80 Copy81

def repaired (g : Graph) (i : Axis) (s : Bool) (r : Nat) : Prop :=
  ∃ R : Graph, fixed R i s ∧ Shore81.edits g R i s ≤ r

theorem localFloor (g H : Graph) (i : Axis) (s : Bool) (r τ : Nat)
    (near : Star81.nearest g H) (gap : τ ≤ distance g H)
    (rep : repaired g i s r) : τ ≤ 2*r + Parity81.value g i := by
  obtain ⟨R, ok, small⟩ := rep
  have := Shore81.floor g R H i s near ok
  omega

theorem three (g H : Graph) (i : Axis) (s : Bool)
    (near : Star81.nearest g H) (gap : 15 ≤ distance g H)
    (rep : repaired g i s 3) : 9 ≤ Parity81.value g i := by
  have := localFloor g H i s 3 15 near gap rep
  omega

theorem two (g H : Graph) (i : Axis) (s : Bool)
    (near : Star81.nearest g H) (gap : 15 ≤ distance g H)
    (rep : repaired g i s 2) : 11 ≤ Parity81.value g i := by
  have := localFloor g H i s 2 15 near gap rep
  omega
#print axioms three
#print axioms two
end Reverse84
