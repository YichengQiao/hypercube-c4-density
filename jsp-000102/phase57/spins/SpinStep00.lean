import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p99_15 : View := ⟨[0,1,3],c15⟩
private def p99_16 : View := ⟨[0,1,2,3],c16⟩
private def p99_17 : View := ⟨[0,1,2,3],c17⟩
private def p99_99 : View := ⟨[1,2,3],c99⟩
def b99 : List Nat := [0,7,15,1024]
def t99 : List View := [p99_15,p99_16,p99_17]
private theorem z99_0_16 : Good (check t99 p99_99) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok99 (g : Nat → Bool) : score [f015,f016,f017] g ≤ eval f099 g :=
  by
    have h15 := convert b99 f015 p99_15 g (by decide +kernel) (same15 g)
    have h16 := convert b99 f016 p99_16 g (by decide +kernel) (same16 g)
    have h17 := convert b99 f017 p99_17 g (by decide +kernel) (same17 g)
    have h99 := convert b99 f099 p99_99 g (by decide +kernel) (same99 g)
    apply compactUpper b99 _ t99 f099 p99_99 g _ h99 (allRuns _ _ z99_0_16)
    change [eval f015 g,eval f016 g,eval f017 g] = [get p99_15 (word b99 g),get p99_16 (word b99 g),get p99_17 (word b99 g)]
    rw [h15, h16, h17]

private def p100_1 : View := ⟨[0],c1⟩
private def p100_99 : View := ⟨[1,0,2],c99⟩
private def p100_100 : View := ⟨[1,2],c100⟩
def b100 : List Nat := [15,7,1024]
def t100 : List View := [p100_1,p100_99]
private theorem z100_0_8 : Good (check t100 p100_100) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok100 (g : Nat → Bool) : score [f001,f099] g ≤ eval f100 g :=
  by
    have h1 := convert b100 f001 p100_1 g (by decide +kernel) (same1 g)
    have h99 := convert b100 f099 p100_99 g (by decide +kernel) (same99 g)
    have h100 := convert b100 f100 p100_100 g (by decide +kernel) (same100 g)
    apply compactUpper b100 _ t100 f100 p100_100 g _ h100 (allRuns _ _ z100_0_8)
    change [eval f001 g,eval f099 g] = [get p100_1 (word b100 g),get p100_99 (word b100 g)]
    rw [h1, h99]

private def p101_18 : View := ⟨[1,2,0,3],c18⟩
private def p101_19 : View := ⟨[1,2,0,3],c19⟩
private def p101_101 : View := ⟨[1,2,3],c101⟩
def b101 : List Nat := [18,1,2,33]
def t101 : List View := [p101_18,p101_19]
private theorem z101_0_16 : Good (check t101 p101_101) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok101 (g : Nat → Bool) : score [f018,f019] g ≤ eval f101 g :=
  by
    have h18 := convert b101 f018 p101_18 g (by decide +kernel) (same18 g)
    have h19 := convert b101 f019 p101_19 g (by decide +kernel) (same19 g)
    have h101 := convert b101 f101 p101_101 g (by decide +kernel) (same101 g)
    apply compactUpper b101 _ t101 f101 p101_101 g _ h101 (allRuns _ _ z101_0_16)
    change [eval f018 g,eval f019 g] = [get p101_18 (word b101 g),get p101_19 (word b101 g)]
    rw [h18, h19]

private def p102_20 : View := ⟨[2,0],c20⟩
private def p102_21 : View := ⟨[1,2,0,3],c21⟩
private def p102_102 : View := ⟨[1,2,3],c102⟩
def b102 : List Nat := [19,1,3,65]
def t102 : List View := [p102_20,p102_21]
private theorem z102_0_16 : Good (check t102 p102_102) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok102 (g : Nat → Bool) : score [f020,f021] g ≤ eval f102 g :=
  by
    have h20 := convert b102 f020 p102_20 g (by decide +kernel) (same20 g)
    have h21 := convert b102 f021 p102_21 g (by decide +kernel) (same21 g)
    have h102 := convert b102 f102 p102_102 g (by decide +kernel) (same102 g)
    apply compactUpper b102 _ t102 f102 p102_102 g _ h102 (allRuns _ _ z102_0_16)
    change [eval f020 g,eval f021 g] = [get p102_20 (word b102 g),get p102_21 (word b102 g)]
    rw [h20, h21]

private def p103_30 : View := ⟨[0,3],c30⟩
private def p103_31 : View := ⟨[1,0,2,3],c31⟩
private def p103_103 : View := ⟨[1,2,3],c103⟩
def b103 : List Nat := [37,35,101,291]
def t103 : List View := [p103_30,p103_31]
private theorem z103_0_16 : Good (check t103 p103_103) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok103 (g : Nat → Bool) : score [f030,f031] g ≤ eval f103 g :=
  by
    have h30 := convert b103 f030 p103_30 g (by decide +kernel) (same30 g)
    have h31 := convert b103 f031 p103_31 g (by decide +kernel) (same31 g)
    have h103 := convert b103 f103 p103_103 g (by decide +kernel) (same103 g)
    apply compactUpper b103 _ t103 f103 p103_103 g _ h103 (allRuns _ _ z103_0_16)
    change [eval f030 g,eval f031 g] = [get p103_30 (word b103 g),get p103_31 (word b103 g)]
    rw [h30, h31]

private def p104_103 : View := ⟨[1,2,0],c103⟩
private def p104_104 : View := ⟨[1,2],c104⟩
def b104 : List Nat := [291,35,101]
def t104 : List View := [p104_103]
private theorem z104_0_8 : Good (check t104 p104_104) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok104 (g : Nat → Bool) : score [f103] g ≤ eval f104 g :=
  by
    have h103 := convert b104 f103 p104_103 g (by decide +kernel) (same103 g)
    have h104 := convert b104 f104 p104_104 g (by decide +kernel) (same104 g)
    apply compactUpper b104 _ t104 f104 p104_104 g _ h104 (allRuns _ _ z104_0_8)
    change [eval f103 g] = [get p104_103 (word b104 g)]
    rw [h103]

private def p105_32 : View := ⟨[0,3],c32⟩
private def p105_33 : View := ⟨[1,0,2,3],c33⟩
private def p105_105 : View := ⟨[1,2,3],c105⟩
def b105 : List Nat := [38,35,102,547]
def t105 : List View := [p105_32,p105_33]
private theorem z105_0_16 : Good (check t105 p105_105) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok105 (g : Nat → Bool) : score [f032,f033] g ≤ eval f105 g :=
  by
    have h32 := convert b105 f032 p105_32 g (by decide +kernel) (same32 g)
    have h33 := convert b105 f033 p105_33 g (by decide +kernel) (same33 g)
    have h105 := convert b105 f105 p105_105 g (by decide +kernel) (same105 g)
    apply compactUpper b105 _ t105 f105 p105_105 g _ h105 (allRuns _ _ z105_0_16)
    change [eval f032 g,eval f033 g] = [get p105_32 (word b105 g),get p105_33 (word b105 g)]
    rw [h32, h33]

private def p106_105 : View := ⟨[1,2,0],c105⟩
private def p106_106 : View := ⟨[1,2],c106⟩
def b106 : List Nat := [547,35,102]
def t106 : List View := [p106_105]
private theorem z106_0_8 : Good (check t106 p106_106) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok106 (g : Nat → Bool) : score [f105] g ≤ eval f106 g :=
  by
    have h105 := convert b106 f105 p106_105 g (by decide +kernel) (same105 g)
    have h106 := convert b106 f106 p106_106 g (by decide +kernel) (same106 g)
    apply compactUpper b106 _ t106 f106 p106_106 g _ h106 (allRuns _ _ z106_0_8)
    change [eval f105 g] = [get p106_105 (word b106 g)]
    rw [h105]

end Spin401
