import Link75
import Deletion75
namespace Original75

theorem sharp (k:Full62.Axis) :
    (∀ g:Full62.Graph, Full62.free g → Deletion75.almost g k → Light71.edgeCount g≤682) ∧
    ∃ g:Full62.Graph, Full62.free g ∧ Deletion75.almost g k ∧ Light71.edgeCount g=682 :=
  Deletion75.sharp k

#print axioms sharp
end Original75
