import L81SpinTables

namespace Spin491
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p91_90 : View := ⟨[1,2,0],c90⟩
private def p91_91 : View := ⟨[1,2],c91⟩
def b91 : List Nat := [1029,5,263]
def t91 : List View := [p91_90]
private theorem z91_0_8 : Good (check t91 p91_91) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok91 (g : Nat → Bool) : score [f090] g ≤ eval f091 g :=
  by
    have h90 := convert b91 f090 p91_90 g (by decide +kernel) (same90 g)
    have h91 := convert b91 f091 p91_91 g (by decide +kernel) (same91 g)
    apply compactUpper b91 _ t91 f091 p91_91 g _ h91 (allRuns _ _ z91_0_8)
    change [eval f090 g] = [get p91_90 (word b91 g)]
    rw [h90]

private def p92_26 : View := ⟨[0,2],c26⟩
private def p92_27 : View := ⟨[0,1,2,3],c27⟩
private def p92_92 : View := ⟨[1,2,3],c92⟩
def b92 : List Nat := [11,13,77,267]
def t92 : List View := [p92_26,p92_27]
private theorem z92_0_16 : Good (check t92 p92_92) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok92 (g : Nat → Bool) : score [f026,f027] g ≤ eval f092 g :=
  by
    have h26 := convert b92 f026 p92_26 g (by decide +kernel) (same26 g)
    have h27 := convert b92 f027 p92_27 g (by decide +kernel) (same27 g)
    have h92 := convert b92 f092 p92_92 g (by decide +kernel) (same92 g)
    apply compactUpper b92 _ t92 f092 p92_92 g _ h92 (allRuns _ _ z92_0_16)
    change [eval f026 g,eval f027 g] = [get p92_26 (word b92 g),get p92_27 (word b92 g)]
    rw [h26, h27]

private def p93_28 : View := ⟨[0,3],c28⟩
private def p93_29 : View := ⟨[1,0,2,3],c29⟩
private def p93_93 : View := ⟨[1,2,3],c93⟩
def b93 : List Nat := [15,13,271,1037]
def t93 : List View := [p93_28,p93_29]
private theorem z93_0_16 : Good (check t93 p93_93) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok93 (g : Nat → Bool) : score [f028,f029] g ≤ eval f093 g :=
  by
    have h28 := convert b93 f028 p93_28 g (by decide +kernel) (same28 g)
    have h29 := convert b93 f029 p93_29 g (by decide +kernel) (same29 g)
    have h93 := convert b93 f093 p93_93 g (by decide +kernel) (same93 g)
    apply compactUpper b93 _ t93 f093 p93_93 g _ h93 (allRuns _ _ z93_0_16)
    change [eval f028 g,eval f029 g] = [get p93_28 (word b93 g),get p93_29 (word b93 g)]
    rw [h28, h29]

private def p94_93 : View := ⟨[1,2,0],c93⟩
private def p94_94 : View := ⟨[1,2],c94⟩
def b94 : List Nat := [1037,13,271]
def t94 : List View := [p94_93]
private theorem z94_0_8 : Good (check t94 p94_94) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok94 (g : Nat → Bool) : score [f093] g ≤ eval f094 g :=
  by
    have h93 := convert b94 f093 p94_93 g (by decide +kernel) (same93 g)
    have h94 := convert b94 f094 p94_94 g (by decide +kernel) (same94 g)
    apply compactUpper b94 _ t94 f094 p94_94 g _ h94 (allRuns _ _ z94_0_8)
    change [eval f093 g] = [get p94_93 (word b94 g)]
    rw [h93]

private def p95_30 : View := ⟨[0,1,2,3],c30⟩
private def p95_31 : View := ⟨[0,1,2,3],c31⟩
private def p95_95 : View := ⟨[1,2,3],c95⟩
def b95 : List Nat := [64,69,77,320]
def t95 : List View := [p95_30,p95_31]
private theorem z95_0_16 : Good (check t95 p95_95) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok95 (g : Nat → Bool) : score [f030,f031] g ≤ eval f095 g :=
  by
    have h30 := convert b95 f030 p95_30 g (by decide +kernel) (same30 g)
    have h31 := convert b95 f031 p95_31 g (by decide +kernel) (same31 g)
    have h95 := convert b95 f095 p95_95 g (by decide +kernel) (same95 g)
    apply compactUpper b95 _ t95 f095 p95_95 g _ h95 (allRuns _ _ z95_0_16)
    change [eval f030 g,eval f031 g] = [get p95_30 (word b95 g),get p95_31 (word b95 g)]
    rw [h30, h31]

private def p96_32 : View := ⟨[0,2],c32⟩
private def p96_33 : View := ⟨[0,1,2,3],c33⟩
private def p96_96 : View := ⟨[1,2,3],c96⟩
def b96 : List Nat := [68,69,197,324]
def t96 : List View := [p96_32,p96_33]
private theorem z96_0_16 : Good (check t96 p96_96) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok96 (g : Nat → Bool) : score [f032,f033] g ≤ eval f096 g :=
  by
    have h32 := convert b96 f032 p96_32 g (by decide +kernel) (same32 g)
    have h33 := convert b96 f033 p96_33 g (by decide +kernel) (same33 g)
    have h96 := convert b96 f096 p96_96 g (by decide +kernel) (same96 g)
    apply compactUpper b96 _ t96 f096 p96_96 g _ h96 (allRuns _ _ z96_0_16)
    change [eval f032 g,eval f033 g] = [get p96_32 (word b96 g),get p96_33 (word b96 g)]
    rw [h32, h33]

private def p97_96 : View := ⟨[1,0,2],c96⟩
private def p97_97 : View := ⟨[1,2],c97⟩
def b97 : List Nat := [197,69,324]
def t97 : List View := [p97_96]
private theorem z97_0_8 : Good (check t97 p97_97) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok97 (g : Nat → Bool) : score [f096] g ≤ eval f097 g :=
  by
    have h96 := convert b97 f096 p97_96 g (by decide +kernel) (same96 g)
    have h97 := convert b97 f097 p97_97 g (by decide +kernel) (same97 g)
    apply compactUpper b97 _ t97 f097 p97_97 g _ h97 (allRuns _ _ z97_0_8)
    change [eval f096 g] = [get p97_96 (word b97 g)]
    rw [h96]

private def p98_34 : View := ⟨[0,3],c34⟩
private def p98_35 : View := ⟨[1,0,2,3],c35⟩
private def p98_98 : View := ⟨[1,2,3],c98⟩
def b98 : List Nat := [70,69,326,581]
def t98 : List View := [p98_34,p98_35]
private theorem z98_0_16 : Good (check t98 p98_98) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok98 (g : Nat → Bool) : score [f034,f035] g ≤ eval f098 g :=
  by
    have h34 := convert b98 f034 p98_34 g (by decide +kernel) (same34 g)
    have h35 := convert b98 f035 p98_35 g (by decide +kernel) (same35 g)
    have h98 := convert b98 f098 p98_98 g (by decide +kernel) (same98 g)
    apply compactUpper b98 _ t98 f098 p98_98 g _ h98 (allRuns _ _ z98_0_16)
    change [eval f034 g,eval f035 g] = [get p98_34 (word b98 g),get p98_35 (word b98 g)]
    rw [h34, h35]

end Spin491
