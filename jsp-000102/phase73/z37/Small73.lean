import Columns73
namespace Small73
open Frame72 Full62 Light71 Boundary69 QuarterCuts69
set_option maxHeartbeats 1200000

/-- The external enumeration uses no edge across i and no heavy edge in the far facet. -/
def packingInput :=
  ∀ g h i j s t, h≠j → i≠j → Columns73.data g h i s →
    holes g h i j s t=4 → holes g h i j s (!t)=9 →
    horizontal g h i j s t=100 → horizontal g h i j s (!t)=109 →
    joins g i j s=37 → interior g h i (!s)=264 →
    Packing73.packing (board g h i s) 85 37

theorem fourForces38 (cube : Quarter69.UpperInputs) (ext : packingInput)
    (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j)
    (s t : Bool) (prof : Paper70.ProfileA g h) (hs : joins g i h s=51)
    (four : holes g h i j s t=4) : 38 ≤ joins g i j s := by
  obtain ⟨d,no⟩ := Columns73.actual g sq h i ne.1 s prof hs
  have q:=sideTotal g h i ne.1 s
  have r:=(row g h i j s t).trans (marginalEq g h i s)
  have nine : holes g h i j s (!t)=9 := by omega
  have a:=Lift69.bound cube g sq h i j ne s t
  have b:=Lift69.bound cube g sq h i j ne s (!t)
  rw [four,show cap 4=100 from rfl] at a
  rw [nine,show cap 9=109 from rfl] at b
  have e:=interior_eq_shore g h i j s t ne
  unfold Boundary69.shore at e
  have f:=ShoreLower69.floor cube g sq h i j s t ne prof.2
  rw [←interior_eq_shore g h i j s t ne] at f
  have total:=ShoreLower69.shoreSum g h i j s t ne prof.2
  rw [←interior_eq_shore g h i j s t ne,←interior_eq_shore g h i j (!s) t ne] at total
  by_cases ok : 38 ≤ joins g i j s
  · exact ok
  · have p:=ext g h i j s t ne.2.1 ne.2.2 d four nine (by omega)
        (by omega) (by omega) (by omega)
    exact (no 0 (.done p)).elim

#print axioms fourForces38
end Small73
