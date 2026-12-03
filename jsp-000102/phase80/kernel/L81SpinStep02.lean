import L81SpinTables

namespace Spin491
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p99_61 : View := ⟨[0,2],c61⟩
private def p99_62 : View := ⟨[0,1,2,3],c62⟩
private def p99_99 : View := ⟨[1,2,3],c99⟩
def b99 : List Nat := [321,326,342,833]
def t99 : List View := [p99_61,p99_62]
private theorem z99_0_16 : Good (check t99 p99_99) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok99 (g : Nat → Bool) : score [f061,f062] g ≤ eval f099 g :=
  by
    have h61 := convert b99 f061 p99_61 g (by decide +kernel) (same61 g)
    have h62 := convert b99 f062 p99_62 g (by decide +kernel) (same62 g)
    have h99 := convert b99 f099 p99_99 g (by decide +kernel) (same99 g)
    apply compactUpper b99 _ t99 f099 p99_99 g _ h99 (allRuns _ _ z99_0_16)
    change [eval f061 g,eval f062 g] = [get p99_61 (word b99 g),get p99_62 (word b99 g)]
    rw [h61, h62]

private def p100_99 : View := ⟨[1,0,2],c99⟩
private def p100_100 : View := ⟨[1,2],c100⟩
def b100 : List Nat := [342,326,833]
def t100 : List View := [p100_99]
private theorem z100_0_8 : Good (check t100 p100_100) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok100 (g : Nat → Bool) : score [f099] g ≤ eval f100 g :=
  by
    have h99 := convert b100 f099 p100_99 g (by decide +kernel) (same99 g)
    have h100 := convert b100 f100 p100_100 g (by decide +kernel) (same100 g)
    apply compactUpper b100 _ t100 f100 p100_100 g _ h100 (allRuns _ _ z100_0_8)
    change [eval f099 g] = [get p100_99 (word b100 g)]
    rw [h99]

private def p101_63 : View := ⟨[0,2],c63⟩
private def p101_64 : View := ⟨[0,1,2,3],c64⟩
private def p101_101 : View := ⟨[1,2,3],c101⟩
def b101 : List Nat := [322,326,358,834]
def t101 : List View := [p101_63,p101_64]
private theorem z101_0_16 : Good (check t101 p101_101) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok101 (g : Nat → Bool) : score [f063,f064] g ≤ eval f101 g :=
  by
    have h63 := convert b101 f063 p101_63 g (by decide +kernel) (same63 g)
    have h64 := convert b101 f064 p101_64 g (by decide +kernel) (same64 g)
    have h101 := convert b101 f101 p101_101 g (by decide +kernel) (same101 g)
    apply compactUpper b101 _ t101 f101 p101_101 g _ h101 (allRuns _ _ z101_0_16)
    change [eval f063 g,eval f064 g] = [get p101_63 (word b101 g),get p101_64 (word b101 g)]
    rw [h63, h64]

private def p102_101 : View := ⟨[1,0,2],c101⟩
private def p102_102 : View := ⟨[1,2],c102⟩
def b102 : List Nat := [358,326,834]
def t102 : List View := [p102_101]
private theorem z102_0_8 : Good (check t102 p102_102) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok102 (g : Nat → Bool) : score [f101] g ≤ eval f102 g :=
  by
    have h101 := convert b102 f101 p102_101 g (by decide +kernel) (same101 g)
    have h102 := convert b102 f102 p102_102 g (by decide +kernel) (same102 g)
    apply compactUpper b102 _ t102 f102 p102_102 g _ h102 (allRuns _ _ z102_0_8)
    change [eval f101 g] = [get p102_101 (word b102 g)]
    rw [h101]

private def p103_43 : View := ⟨[1,0],c43⟩
private def p103_44 : View := ⟨[1,2,3,0],c44⟩
private def p103_103 : View := ⟨[1,2,3],c103⟩
def b103 : List Nat := [387,259,260,324]
def t103 : List View := [p103_43,p103_44]
private theorem z103_0_16 : Good (check t103 p103_103) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok103 (g : Nat → Bool) : score [f043,f044] g ≤ eval f103 g :=
  by
    have h43 := convert b103 f043 p103_43 g (by decide +kernel) (same43 g)
    have h44 := convert b103 f044 p103_44 g (by decide +kernel) (same44 g)
    have h103 := convert b103 f103 p103_103 g (by decide +kernel) (same103 g)
    apply compactUpper b103 _ t103 f103 p103_103 g _ h103 (allRuns _ _ z103_0_16)
    change [eval f043 g,eval f044 g] = [get p103_43 (word b103 g),get p103_44 (word b103 g)]
    rw [h43, h44]

private def p104_49 : View := ⟨[0,3],c49⟩
private def p104_50 : View := ⟨[1,2,0,3],c50⟩
private def p104_104 : View := ⟨[1,2,3],c104⟩
def b104 : List Nat := [390,260,262,772]
def t104 : List View := [p104_49,p104_50]
private theorem z104_0_16 : Good (check t104 p104_104) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok104 (g : Nat → Bool) : score [f049,f050] g ≤ eval f104 g :=
  by
    have h49 := convert b104 f049 p104_49 g (by decide +kernel) (same49 g)
    have h50 := convert b104 f050 p104_50 g (by decide +kernel) (same50 g)
    have h104 := convert b104 f104 p104_104 g (by decide +kernel) (same104 g)
    apply compactUpper b104 _ t104 f104 p104_104 g _ h104 (allRuns _ _ z104_0_16)
    change [eval f049 g,eval f050 g] = [get p104_49 (word b104 g),get p104_50 (word b104 g)]
    rw [h49, h50]

private def p105_104 : View := ⟨[1,2,0],c104⟩
private def p105_105 : View := ⟨[1,2],c105⟩
def b105 : List Nat := [772,260,262]
def t105 : List View := [p105_104]
private theorem z105_0_8 : Good (check t105 p105_105) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok105 (g : Nat → Bool) : score [f104] g ≤ eval f105 g :=
  by
    have h104 := convert b105 f104 p105_104 g (by decide +kernel) (same104 g)
    have h105 := convert b105 f105 p105_105 g (by decide +kernel) (same105 g)
    apply compactUpper b105 _ t105 f105 p105_105 g _ h105 (allRuns _ _ z105_0_8)
    change [eval f104 g] = [get p105_104 (word b105 g)]
    rw [h104]

private def p106_51 : View := ⟨[0,3],c51⟩
private def p106_52 : View := ⟨[1,2,0,3],c52⟩
private def p106_106 : View := ⟨[1,2,3],c106⟩
def b106 : List Nat := [391,260,263,1284]
def t106 : List View := [p106_51,p106_52]
private theorem z106_0_16 : Good (check t106 p106_106) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok106 (g : Nat → Bool) : score [f051,f052] g ≤ eval f106 g :=
  by
    have h51 := convert b106 f051 p106_51 g (by decide +kernel) (same51 g)
    have h52 := convert b106 f052 p106_52 g (by decide +kernel) (same52 g)
    have h106 := convert b106 f106 p106_106 g (by decide +kernel) (same106 g)
    apply compactUpper b106 _ t106 f106 p106_106 g _ h106 (allRuns _ _ z106_0_16)
    change [eval f051 g,eval f052 g] = [get p106_51 (word b106 g),get p106_52 (word b106 g)]
    rw [h51, h52]

end Spin491
