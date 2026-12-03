import Far72
import Sharp72

namespace Odd72
open Holes68.Physical LocalCaps63

theorem number : Holes68.Far72.cases.length = 546 := by
  have t := congrArg List.length Holes68.Far72.caseIds
  simpa only [List.length_map, List.length_range] using t

theorem upper (cover : PhysicalCover Holes68.Far72.cases) (caps : CapacityInput)
    (h : Nat) (a b : Mask) (hh : 52 ≤ heavy h)
    (hf : squareFree h a b) (ho : oddCols (counts a b)) : total (counts a b) ≤ 244 :=
  bound _ cover caps Holes68.Far72.noPhysicalBoard h a b hh hf ho

theorem exact244 (cover : PhysicalCover Holes68.Far72.cases) (caps : CapacityInput) :
    (∀ h a b, 52 ≤ heavy h → squareFree h a b → oddCols (counts a b) → total (counts a b) ≤ 244) ∧
    (∃ h a b, heavy h = 52 ∧ squareFree h a b ∧ oddCols (counts a b) ∧ total (counts a b)=244) :=
  ⟨upper cover caps,sharp⟩

#print axioms exact244
end Odd72
