import Columns73
namespace Mixed73
open Frame72 Full62 Light71 Boundary69 QuarterCuts69
set_option maxHeartbeats 1200000

def good (g : Graph) (h i j : Axis) (s t : Bool) :=
  (∀ a : Axis, a≠h → a≠i → joins g i a s % 2 = 1) ∧
  (∀ a : Axis, a≠h → a≠i → a≠j →
    column g a i j s t = 19 ∨ column g a i j s t = 21)

/-- Input on oriented prisms and two far sheets. It does not impose a
    cardinality or any mixed-square condition on the unknown join sets. -/
def packingInput :=
  ∀ g h i j s t, h≠j → i≠j → Columns73.data g h i s →
    holes g h i j s t=5 → holes g h i j s (!t)=8 →
    horizontal g h i j s t=101 → horizontal g h i j s (!t)=108 →
    joins g i j s=37 → interior g h i (!s)=264 →
    good g h i j s t ∨ Packing73.packing (board g h i s) 85 37

theorem oddIf37 (cube : Quarter69.UpperInputs) (ext : packingInput)
    (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j)
    (s t : Bool) (prof : Paper70.ProfileA g h) (hs : joins g i h s=51)
    (five : holes g h i j s t=5) (upper : joins g i j s≤37) :
    joins g i j s=37 ∧ interior g h i s=246 ∧
    horizontal g h i j s t=101 ∧ good g h i j s t := by
  obtain ⟨d,no⟩ := Columns73.actual g sq h i ne.1 s prof hs
  have q:=sideTotal g h i ne.1 s
  have r:=(row g h i j s t).trans (marginalEq g h i s)
  have eight : holes g h i j s (!t)=8 := by omega
  have a:=Lift69.bound cube g sq h i j ne s t
  have b:=Lift69.bound cube g sq h i j ne s (!t)
  rw [five,show cap 5=101 from rfl] at a
  rw [eight,show cap 8=108 from rfl] at b
  have e:=interior_eq_shore g h i j s t ne
  unfold Boundary69.shore at e
  have f:=ShoreLower69.floor cube g sq h i j s t ne prof.2
  rw [←interior_eq_shore g h i j s t ne] at f
  have total:=ShoreLower69.shoreSum g h i j s t ne prof.2
  rw [←interior_eq_shore g h i j s t ne,←interior_eq_shore g h i j (!s) t ne] at total
  obtain ans | bad := ext g h i j s t ne.2.1 ne.2.2 d five eight (by omega)
        (by omega) (by omega) (by omega)
  · exact ⟨by omega,by omega,by omega,ans⟩
  · exact (no 0 (.done bad)).elim

#print axioms oddIf37
end Mixed73
