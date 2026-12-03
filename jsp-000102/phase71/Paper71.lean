import Bounds71
import Light71
import Adj70
import FourCase71
import FiveCase71
import EndCase71
import Grouped71_0_1055
import Winner71
import Matches71

namespace Paper71
open Full62 QuarterCuts69 Bounds71
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def reaches := ∃ p ∈ Grouped71_0_1055.cases, ∃ w ∈ p.goals, ∃ a b,
  Holes68.Physical.squareFree p.board.holes a b ∧ Holes68.Physical.goalsMet w a b

def columnCover := ∀ (g : Graph), free g → ∀ h i, h≠i → ∀ s,
  51 ≤ Boundary69.joins g i h s → 249 ≤ Light71.interior g h i s → reaches

theorem column51 (c : columnCover) : Light71.WideUpper := by
  intro g sq h i hi s large
  by_cases x : 249 ≤ Light71.interior g h i s
  · obtain ⟨p,hp,w,hw,a,b,ok,met⟩ := c g sq h i hi s large x
    exact False.elim (Grouped71_0_1055.noPhysicalSheet p hp w hw a b ok met)
  · omega

def fits (l : List Holes68.Board) := ∃ p ∈ l, ∃ v, Holes68.Sat v p.full
def six := ∃ p ∈ Holes68.Adj70.cases, ∃ a b,
  Holes68.Physical.squareFree p.board.holes a b ∧ Holes68.Physical.goalsMet p.board.goals a b
def four := fits FourCase71.cases ∨ fits EndCase71.cases ∨
  ∃ r ∈ Sites71.rows, Matches71.Physical r
def tight (g : Graph) (h i j : Axis) (s t : Bool) :=
  Adjacent g h i j s t ∧ Boundary69.shore g h i j s t = 246 ∧
    246 ≤ Boundary69.shore g h j i t s ∧ Boundary69.shore g h j i t s ≤ 248

/-- Native geometry, matching, catalogue and CNF coverage obligations. -/
structure Inputs : Prop where
  column : columnCover
  near : Paper70.NearCoverage
  large : ∀ g h i j s t, Adjacent g h i j s t → holes g h i j s t=6 →
    247 ≤ Boundary69.shore g h i j s t → Boundary69.shore g h i j s t ≤ 248 →
    44 ≤ Relabel67.holeCount g i h false + Relabel67.holeCount g i h true
  weak : ∀ g h i j s t, tight g h i j s t → holes g h i j s t=3 →
    (Boundary69.joins g i j s ≤ 40 ∧ horizontal g h i j s t + horizontal g h i j s (!t) ≤ 204) ∨
    (Boundary69.joins g i j s ≤ 42 ∧ horizontal g h i j s t + horizontal g h i j s (!t) ≤ 203)
  c4 : ∀ g h i j s t, tight g h i j s t → holes g h i j s t=4 → four
  c5 : ∀ g h i j s t, tight g h i j s t → holes g h i j s t=5 → fits FiveCase71.cases
  c6 : ∀ g h i j s t, tight g h i j s t → holes g h i j s t=6 → six

private theorem upper (c : columnCover) (g : Graph) (sq : free g) (h i j : Axis)
    (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) (p : Relabel67.holeCount g h i s ≤ 13) :
    Boundary69.shore g h i j s t ≤ 248 := by
  have n := Light71.sideTotal g h i ne.1 s
  rw [←Light71.interior_eq_shore g h i j s t ne]
  exact column51 c g sq h i ne.1 s (by omega)

theorem noAdjacent (facts : Quarter69.UpperInputs) (ext : Inputs)
    (g : Graph) (h i j : Axis) (s t : Bool) : ¬Adjacent g h i j s t := by
  intro a
  have ⟨sq,prof,ne,p,q⟩ := a
  have lo := ShoreLower69.floor facts g sq h i j s t ne prof.2
  have hi := upper ext.column g sq h i j ne s t (by omega)
  by_cases larger : 247 ≤ Boundary69.shore g h i j s t
  · obtain ⟨r,mem,good,d,b,e⟩ := ext.near g h i j s t sq ne p larger
    have half := Proof70.rawBalanced r mem good d b
    have loss := ext.large g h i j s t a (by omega) larger hi
    have all := Light71.sumHoles g i h (Ne.symm ne.1) false
    change Relabel67.holeCount g i h false + Relabel67.holeCount g i h true +
      Physical66.direction g i = 128 at all
    have col := prof.2 i (Ne.symm ne.1)
    omega
  · have rev : h≠j ∧ h≠i ∧ j≠i := ⟨ne.2.1,ne.1,Ne.symm ne.2.2⟩
    have cut : tight g h i j s t := ⟨a, by omega,
      ShoreLower69.floor facts g sq h j i t s rev prof.2, upper ext.column g sq h j i rev t s (by omega)⟩
    rcases overlap facts g h i j s t a with k|k|k|k
    · unfold Boundary69.shore at lo
      rcases ext.weak g h i j s t cut k with y|y <;> omega
    · rcases ext.c4 g h i j s t cut k with ⟨v,hv,x,hx⟩|⟨v,hv,x,hx⟩|⟨r,hr,m⟩
      · exact FourCase71.impossible v hv x hx
      · exact EndCase71.impossible v hv x hx
      · exact Matches71.noPhysical r hr m
    · obtain ⟨v,hv,x,hx⟩ := ext.c5 g h i j s t cut k
      exact FiveCase71.impossible v hv x hx
    · obtain ⟨v,hv,x,y,ok,met⟩ := ext.c6 g h i j s t cut k
      exact Holes68.Adj70.noPhysicalBoard v hv x y ok met

theorem otherSides (facts : Quarter69.UpperInputs) (ext : Inputs)
    (marks : Interface69.markedCover) (c4 : Paper70.FourCoverage) (c5 : Paper70.FiveCoverage)
    (g : Graph) (sq : free g) (h i j : Axis) (s t : Bool)
    (ne : h≠i ∧ h≠j ∧ i≠j) (prof : Paper70.ProfileA g h)
    (p : Relabel67.holeCount g h i s=12) (floor : ∀ u, 12 ≤ Relabel67.holeCount g h j u) :
    14 ≤ Relabel67.holeCount g h j t ∧ Relabel67.holeCount g h j t ≤ 26 := by
  have minSide (u : Bool) : 14 ≤ Relabel67.holeCount g h j u := by
    have a := floor u
    have b : Relabel67.holeCount g h j u ≠ 12 := fun eq =>
      ne.2.2 (Paper70.atMostOne facts marks ext.near c4 c5 g sq h i j s u ne.1 ne.2.1 prof p eq)
    have c : Relabel67.holeCount g h j u ≠ 13 := fun eq =>
      noAdjacent facts ext g h i j s u ⟨sq,prof,ne,p,eq⟩
    omega
  have first := minSide t
  have second := minSide (!t)
  have all := Light71.sumHoles g h j ne.2.1 t
  have count := prof.1
  omega

#print axioms column51
#print axioms noAdjacent
#print axioms otherSides
end Paper71
