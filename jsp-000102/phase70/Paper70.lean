import Proof70
import Physical70
import Opposite70
import Paper69

namespace Paper70
open Full62 QuarterCuts69
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- The chart of a 12-hole shore after trimming only ordinary edges down to 247.
    The queried bit and its sign may change under normalization. -/
def embeds247 (g : Graph) (h i j : Axis) (s t : Bool) : Prop :=
  ∃ r ∈ Tables70.rows, Proof70.InEveryFrame (Tables70.key r) ∧
    ∃ a : Fin 6, ∃ b : Bool, holes g h i j s t =
      Balance69.half (Tables70.key r).1 a.val b

def NearCoverage : Prop :=
  ∀ (g : Graph) (h i j : Axis) (s t : Bool), free g → h≠i ∧ h≠j ∧ i≠j →
    Relabel67.holeCount g h i s=12 → 247 ≤ Boundary69.shore g h i j s t →
    embeds247 g h i j s t

def ProfileA (g : Graph) (h : Axis) :=
  Physical66.direction g h = 88 ∧ ∀ d, d≠h → Physical66.direction g d=85

def TightPair (g : Graph) (h i j : Axis) (s t : Bool) :=
  free g ∧ ProfileA g h ∧ (h≠i ∧ h≠j ∧ i≠j) ∧
  Relabel67.holeCount g h i s=12 ∧ Relabel67.holeCount g h j t=12 ∧
  Boundary69.shore g h i j s t=246 ∧ Boundary69.shore g h j i t s=246

/-- Geometric coverage of the two physical chart lists. -/
def FourCoverage : Prop :=
  ∀ g h i j s t, TightPair g h i j s t → holes g h i j s t=4 →
    ∃ p ∈ Four70.cases, ∃ m, Physical70.counted p m

def FiveCoverage : Prop :=
  ∀ g h i j s t, TightPair g h i j s t → holes g h i j s t=5 →
    Opposite70.BadCompletion

theorem exactNear (facts : Quarter69.UpperInputs) (c : NearCoverage)
    (g : Graph) (sq : free g) (h i j : Axis) (s t : Bool)
    (ne : h≠i ∧ h≠j ∧ i≠j) (prof : ProfileA g h)
    (first : Relabel67.holeCount g h i s=12)
    (low : holes g h i j s t < 6) : Boundary69.shore g h i j s t=246 := by
  have floor := ShoreLower69.floor facts g sq h i j s t ne prof.2
  by_cases larger : 247 ≤ Boundary69.shore g h i j s t
  · obtain ⟨r,mem,good,a,b,e⟩ := c g h i j s t sq ne first larger
    have := Proof70.rawBalanced r mem good a b
    omega
  · omega

theorem atMostOne (facts : Quarter69.UpperInputs) (marks : Interface69.markedCover)
    (near : NearCoverage) (four : FourCoverage) (five : FiveCoverage)
    (g : Graph) (sq : free g) (h i j : Axis) (s t : Bool)
    (hi : h≠i) (hj : h≠j) (prof : ProfileA g h)
    (first : Relabel67.holeCount g h i s=12) (second : Relabel67.holeCount g h j t=12) :
    i = j := by
  by_cases distinct : i=j
  · exact distinct
  exfalso
  have ne : h≠i ∧ h≠j ∧ i≠j := ⟨hi,hj,distinct⟩
  have pair := Paper69.twoTwelves facts marks g sq h i j s t ne prof.2 first second
  have flip : holes g h j i t s = holes g h i j s t := by
    simp only [holes,loc,half,List.filter_filter,Bool.and_comm]
  have left := exactNear facts near g sq h i j s t ne prof first (by omega)
  have right := exactNear facts near g sq h j i t s ⟨hj,hi,Ne.symm distinct⟩ prof second (by omega)
  have tight : TightPair g h i j s t := ⟨sq,prof,ne,first,second,left,right⟩
  rcases pair with x | x
  · obtain ⟨p,hp,v,hv⟩ := four g h i j s t tight x
    exact Physical70.noCompletion p hp v hv
  · exact Opposite70.excludes (five g h i j s t tight x)

#print axioms exactNear
#print axioms atMostOne
end Paper70
