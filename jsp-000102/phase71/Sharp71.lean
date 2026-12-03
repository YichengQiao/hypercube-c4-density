import C50
import Grouped71_0_1055
import Winner71
import Winner72

namespace Sharp71
open Holes68 Holes68.Physical LocalCaps63
set_option maxRecDepth 16000
abbrev Bits := Nat → Bool
def designated (holes : Nat) :=
  ((List.range 64).filter (fun x => !(holes.testBit x))).length
def ordinary (a b : Bits) :=
  ((List.range 6).map (fun d => pairCount (col d) a b)).sum
def attains (k n : Nat) :=
  ∃ h a b, squareFree h a b ∧ designated h=k ∧ ordinary a b+designated h=n
def maximum (k n : Nat) := attains k n ∧ ∀ m, attains k m → m ≤ n
/-- Native trimming, enumeration of marked cuts and simultaneous frame changes. -/
def covers (ps : List ColumnGroup71.Sheet) (k threshold : Nat) :=
  ∀ h a b, squareFree h a b → designated h=k → threshold ≤ ordinary a b →
    ∃ p ∈ ps, ∃ q ∈ p.goals, ∃ x y, squareFree p.board.holes x y ∧ goalsMet q x y

theorem exact50 (cover : covers C50.cases 50 253) : maximum 50 302 := by
  constructor
  · exact ⟨Winner72.holeWord, Winner72.layer 0, Winner72.layer 64,
      Winner72.winner.1, Winner72.winner.2.1, Winner72.winner.2.2.2.1⟩
  · rintro m ⟨h,a,b,sq,des,sz⟩
    by_cases high : 253 ≤ ordinary a b
    · obtain ⟨p,hp,q,hq,x,y,free,met⟩ := cover h a b sq des high
      exact False.elim (C50.noPhysicalSheet p hp q hq x y free met)
    · omega

theorem exact51 (cover : covers Grouped71_0_1055.cases 51 249) : maximum 51 299 := by
  constructor
  · exact ⟨Winner71.holeWord, Winner71.layer 0, Winner71.layer 64,
      Winner71.winner.1, Winner71.winner.2.1, Winner71.winner.2.2.2.1⟩
  · rintro m ⟨h,a,b,sq,des,sz⟩
    by_cases high : 249 ≤ ordinary a b
    · obtain ⟨p,hp,q,hq,x,y,free,met⟩ := cover h a b sq des high
      exact False.elim (Grouped71_0_1055.noPhysicalSheet p hp q hq x y free met)
    · omega
#print axioms exact50
#print axioms exact51
end Sharp71
