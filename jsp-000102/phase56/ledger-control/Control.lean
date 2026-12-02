import ControlData
open Row353

namespace Row353Control

def graph (e : Nat) : Bool := mask.testBit e

def edgeCodes := (List.range 256).flatMap fun x =>
  ((List.range 8).filter fun i => !x.testBit i).map fun i => 8*x+i

-- The actual graph has the specified syndrome and meets no full square.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical_control :
    (edgeCodes.filter graph).length = 667 ∧
    (faces.filter (full graph)).length = 0 ∧
    (faces.filter fun f => !(odd graph f)).length = 53 ∧
    (faces.filter (empty graph)).length = 4 ∧
    faces.all (odd (source graph)) = true := by decide +kernel

#print axioms physical_control
end Row353Control
