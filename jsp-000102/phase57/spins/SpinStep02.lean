import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p115_114 : View := ⟨[1,2,0],c114⟩
private def p115_115 : View := ⟨[1,2],c115⟩
def b115 : List Nat := [1098,74,79]
def t115 : List View := [p115_114]
private theorem z115_0_8 : Good (check t115 p115_115) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok115 (g : Nat → Bool) : score [f114] g ≤ eval f115 g :=
  by
    have h114 := convert b115 f114 p115_114 g (by decide +kernel) (same114 g)
    have h115 := convert b115 f115 p115_115 g (by decide +kernel) (same115 g)
    apply compactUpper b115 _ t115 f115 p115_115 g _ h115 (allRuns _ _ z115_0_8)
    change [eval f114 g] = [get p115_114 (word b115 g)]
    rw [h114]

private def p116_37 : View := ⟨[1,0],c37⟩
private def p116_38 : View := ⟨[1,2,3,0],c38⟩
private def p116_116 : View := ⟨[1,2,3],c116⟩
def b116 : List Nat := [192,64,68,76]
def t116 : List View := [p116_37,p116_38]
private theorem z116_0_16 : Good (check t116 p116_116) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok116 (g : Nat → Bool) : score [f037,f038] g ≤ eval f116 g :=
  by
    have h37 := convert b116 f037 p116_37 g (by decide +kernel) (same37 g)
    have h38 := convert b116 f038 p116_38 g (by decide +kernel) (same38 g)
    have h116 := convert b116 f116 p116_116 g (by decide +kernel) (same116 g)
    apply compactUpper b116 _ t116 f116 p116_116 g _ h116 (allRuns _ _ z116_0_16)
    change [eval f037 g,eval f038 g] = [get p116_37 (word b116 g),get p116_38 (word b116 g)]
    rw [h37, h38]

private def p117_48 : View := ⟨[3,0],c48⟩
private def p117_49 : View := ⟨[1,2,3,0],c49⟩
private def p117_117 : View := ⟨[1,2,3],c117⟩
def b117 : List Nat := [194,66,68,100]
def t117 : List View := [p117_48,p117_49]
private theorem z117_0_16 : Good (check t117 p117_117) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok117 (g : Nat → Bool) : score [f048,f049] g ≤ eval f117 g :=
  by
    have h48 := convert b117 f048 p117_48 g (by decide +kernel) (same48 g)
    have h49 := convert b117 f049 p117_49 g (by decide +kernel) (same49 g)
    have h117 := convert b117 f117 p117_117 g (by decide +kernel) (same117 g)
    apply compactUpper b117 _ t117 f117 p117_117 g _ h117 (allRuns _ _ z117_0_16)
    change [eval f048 g,eval f049 g] = [get p117_48 (word b117 g),get p117_49 (word b117 g)]
    rw [h48, h49]

private def p118_56 : View := ⟨[0,3],c56⟩
private def p118_57 : View := ⟨[1,2,0,3],c57⟩
private def p118_118 : View := ⟨[1,2,3],c118⟩
def b118 : List Nat := [199,68,71,1092]
def t118 : List View := [p118_56,p118_57]
private theorem z118_0_16 : Good (check t118 p118_118) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok118 (g : Nat → Bool) : score [f056,f057] g ≤ eval f118 g :=
  by
    have h56 := convert b118 f056 p118_56 g (by decide +kernel) (same56 g)
    have h57 := convert b118 f057 p118_57 g (by decide +kernel) (same57 g)
    have h118 := convert b118 f118 p118_118 g (by decide +kernel) (same118 g)
    apply compactUpper b118 _ t118 f118 p118_118 g _ h118 (allRuns _ _ z118_0_16)
    change [eval f056 g,eval f057 g] = [get p118_56 (word b118 g),get p118_57 (word b118 g)]
    rw [h56, h57]

private def p119_70 : View := ⟨[0,3],c70⟩
private def p119_71 : View := ⟨[1,2,0,3],c71⟩
private def p119_119 : View := ⟨[1,2,3],c119⟩
def b119 : List Nat := [207,76,79,1100]
def t119 : List View := [p119_70,p119_71]
private theorem z119_0_16 : Good (check t119 p119_119) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok119 (g : Nat → Bool) : score [f070,f071] g ≤ eval f119 g :=
  by
    have h70 := convert b119 f070 p119_70 g (by decide +kernel) (same70 g)
    have h71 := convert b119 f071 p119_71 g (by decide +kernel) (same71 g)
    have h119 := convert b119 f119 p119_119 g (by decide +kernel) (same119 g)
    apply compactUpper b119 _ t119 f119 p119_119 g _ h119 (allRuns _ _ z119_0_16)
    change [eval f070 g,eval f071 g] = [get p119_70 (word b119 g),get p119_71 (word b119 g)]
    rw [h70, h71]

private def p120_119 : View := ⟨[1,2,0],c119⟩
private def p120_120 : View := ⟨[1,2],c120⟩
def b120 : List Nat := [1100,76,79]
def t120 : List View := [p120_119]
private theorem z120_0_8 : Good (check t120 p120_120) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok120 (g : Nat → Bool) : score [f119] g ≤ eval f120 g :=
  by
    have h119 := convert b120 f119 p120_119 g (by decide +kernel) (same119 g)
    have h120 := convert b120 f120 p120_120 g (by decide +kernel) (same120 g)
    apply compactUpper b120 _ t120 f120 p120_120 g _ h120 (allRuns _ _ z120_0_8)
    change [eval f119 g] = [get p120_119 (word b120 g)]
    rw [h119]

private def p121_50 : View := ⟨[2,0],c50⟩
private def p121_51 : View := ⟨[1,2,3,0],c51⟩
private def p121_121 : View := ⟨[1,2,3],c121⟩
def b121 : List Nat := [322,66,69,101]
def t121 : List View := [p121_50,p121_51]
private theorem z121_0_16 : Good (check t121 p121_121) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok121 (g : Nat → Bool) : score [f050,f051] g ≤ eval f121 g :=
  by
    have h50 := convert b121 f050 p121_50 g (by decide +kernel) (same50 g)
    have h51 := convert b121 f051 p121_51 g (by decide +kernel) (same51 g)
    have h121 := convert b121 f121 p121_121 g (by decide +kernel) (same121 g)
    apply compactUpper b121 _ t121 f121 p121_121 g _ h121 (allRuns _ _ z121_0_16)
    change [eval f050 g,eval f051 g] = [get p121_50 (word b121 g),get p121_51 (word b121 g)]
    rw [h50, h51]

private def p122_58 : View := ⟨[1,0],c58⟩
private def p122_59 : View := ⟨[1,2,0,3],c59⟩
private def p122_122 : View := ⟨[1,2,3],c122⟩
def b122 : List Nat := [327,69,71,1093]
def t122 : List View := [p122_58,p122_59]
private theorem z122_0_16 : Good (check t122 p122_122) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok122 (g : Nat → Bool) : score [f058,f059] g ≤ eval f122 g :=
  by
    have h58 := convert b122 f058 p122_58 g (by decide +kernel) (same58 g)
    have h59 := convert b122 f059 p122_59 g (by decide +kernel) (same59 g)
    have h122 := convert b122 f122 p122_122 g (by decide +kernel) (same122 g)
    apply compactUpper b122 _ t122 f122 p122_122 g _ h122 (allRuns _ _ z122_0_16)
    change [eval f058 g,eval f059 g] = [get p122_58 (word b122 g),get p122_59 (word b122 g)]
    rw [h58, h59]

end Spin401
