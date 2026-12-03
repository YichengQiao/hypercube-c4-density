import Mixed73
namespace Odd58
open Frame72 Full62 Light71 Boundary69 QuarterCuts69
set_option maxHeartbeats 1200000

/-- Remaining native enumeration. Squares involving the unknown cutting
    edges or the far heavy edges are absent from the hypothesis. -/
def packingInput :=
  ∀ g h i j s t, h≠j → i≠j → Columns73.data g h i s →
    holes g h i j s t=5 → holes g h i j s (!t)=8 →
    horizontal g h i j s t=101 → horizontal g h i j s (!t)=108 →
    joins g i j s=37 → interior g h i (!s)=264 →
    Mixed73.good g h i j s t → Packing73.packing (board g h i s) 85 37

theorem fiveForces38 (cube : Quarter69.UpperInputs)
    (mixed : Mixed73.packingInput) (odd : packingInput)
    (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j)
    (s t : Bool) (prof : Paper70.ProfileA g h) (hs : joins g i h s=51)
    (five : holes g h i j s t=5) : 38 ≤ joins g i j s := by
  by_cases upper : joins g i j s ≤ 37
  · obtain ⟨eq,near,a,good⟩ :=
      Mixed73.oddIf37 cube mixed g sq h i j ne s t prof hs five upper
    obtain ⟨d,no⟩ := Columns73.actual g sq h i ne.1 s prof hs
    have q:=sideTotal g h i ne.1 s
    have r:=(row g h i j s t).trans (marginalEq g h i s)
    have eight : holes g h i j s (!t)=8 := by omega
    have e:=interior_eq_shore g h i j s t ne
    unfold Boundary69.shore at e
    have total:=ShoreLower69.shoreSum g h i j s t ne prof.2
    rw [←interior_eq_shore g h i j s t ne,←interior_eq_shore g h i j (!s) t ne] at total
    have bad:=odd g h i j s t ne.2.1 ne.2.2 d five eight a (by omega) eq (by omega) good
    exact (no 0 (.done bad)).elim
  · omega

#print axioms fiveForces38
end Odd58
