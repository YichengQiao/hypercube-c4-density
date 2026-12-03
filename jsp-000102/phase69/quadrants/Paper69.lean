import Interface69
import ShoreLower69

namespace Paper69
open Full62 QuarterCuts69

/-- On the actual eight-cube, any two twelve-hole light sides have four or five
    common missing heavy edges. The external inputs concern only six-cubes or smaller. -/
theorem twoTwelvesViaWeak (facts : Quarter69.UpperInputs) (census : Interface69.highCensus)
    (g : Graph) (sq : free g) (h i j : Axis) (s t : Bool) (ne : h≠i ∧ h≠j ∧ i≠j)
    (light : ∀d,d≠h → Physical66.direction g d=85)
    (first : Relabel67.holeCount g h i s=12) (second : Relabel67.holeCount g h j t=12) :
    holes g h i j s t=4 ∨ holes g h i j s t=5 := by
  have ordinary (d : Axis) (mem : d∈others h i j) : Physical66.direction g d=85 := by
    have test : (d≠h ∧ d≠i) ∧ d≠j := by simpa [others] using (List.mem_filter.mp mem).2
    exact light d test.1.1
  refine Boundary69.fourOrFive facts g sq h i j s t ne ordinary
    ((marginalEq g h i s).trans first) ((marginalEq g h j t).trans second)
    (ShoreLower69.floor facts g sq h i j s t ne light) ?_
  exact Interface69.localBound census g sq h i j ne s t

/-- The external marked coverage supplies vertex/edge charts to the 122 rows.
    The weak-address property follows by transport and a checked finite scan. -/
theorem twoTwelves (facts : Quarter69.UpperInputs) (cover : Interface69.markedCover)
    (g : Graph) (sq : free g) (h i j : Axis) (s t : Bool) (ne : h≠i ∧ h≠j ∧ i≠j)
    (light : ∀d,d≠h → Physical66.direction g d=85)
    (first : Relabel67.holeCount g h i s=12) (second : Relabel67.holeCount g h j t=12) :
    holes g h i j s t=4 ∨ holes g h i j s t=5 :=
  twoTwelvesViaWeak facts (Interface69.fromCover cover) g sq h i j s t ne light first second

#print axioms twoTwelvesViaWeak
#print axioms twoTwelves
end Paper69
