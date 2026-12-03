import Odd72

namespace Odd72
open Holes68.Physical LocalCaps63

def sampleHoles : Nat := 82269864480351360
def sampleA : Nat := 3621951337502470575770453891735848058411936445757202731004
def sampleB : Nat := 5823410017987576980126459373163557945734318818567644509547

private theorem sampleValid :
    (gluedFaces ids faces ends).all (fun f => f.any
      (fun t => !(selected sampleA.testBit sampleB.testBit sampleHoles.testBit t))) = true := by
  native_decide

theorem sampleFree : squareFree sampleHoles sampleA.testBit sampleB.testBit := by
  intro f hf
  obtain ⟨s,hs,z⟩ := List.any_eq_true.mp (List.all_eq_true.mp sampleValid f hf)
  exact ⟨s,hs,by simpa using z⟩

theorem sampleCounts : heavy sampleHoles = 52 ∧
    (List.range 6).map (counts sampleA.testBit sampleB.testBit) = [39,39,41,41,41,43] ∧
    total (counts sampleA.testBit sampleB.testBit) = 244 := by native_decide

theorem sampleOdd : oddCols (counts sampleA.testBit sampleB.testBit) := by
  have ok : (List.range 6).all (fun d => counts sampleA.testBit sampleB.testBit d % 2 == 1) = true := by
    native_decide
  intro d hd
  exact beq_iff_eq.mp (List.all_eq_true.mp ok d (List.mem_range.mpr hd))

theorem sharp : ∃ h a b, heavy h = 52 ∧ squareFree h a b ∧ oddCols (counts a b) ∧ total (counts a b)=244 :=
  ⟨sampleHoles,sampleA.testBit,sampleB.testBit,sampleCounts.1,sampleFree,sampleOdd,sampleCounts.2.2⟩

#print axioms sharp
end Odd72
