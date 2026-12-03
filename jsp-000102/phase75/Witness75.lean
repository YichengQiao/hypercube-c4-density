import Gauge75
namespace Witness75
open Core75 Fold75 Bound75 Gauge75
set_option maxRecDepth 36000
set_option maxHeartbeats 0

/-- Gauge extracted from the original edge list by witness75.py. -/
def word : Nat := 0xb03b3e56c1a95e45e61a5454abc4c4ad99b6a15ea1c0b69b2be3a9ca4a565eb6
def graph := build word.testBit

theorem size : edgeCount graph=682:=by
  unfold edgeCount graph
  simp only [encode]
  decide +kernel

theorem sharp (k : Axis) :
    (∀ g,free g→oddShores g k→edgeCount g≤682) ∧
    ∃ g,free g ∧ oddShores g k ∧ edgeCount g=682:=by
  obtain ⟨ok,odd⟩:=good word.testBit
  exact ⟨fun g f h=>twoOdd g f k h,graph,ok,odd k,size⟩
#print axioms size
#print axioms sharp
end Witness75
