import L81SpinTables

namespace Spin491
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p115_11 : View := ⟨[0],c11⟩
private def p115_100 : View := ⟨[1,0],c100⟩
private def p115_112 : View := ⟨[0,2],c112⟩
private def p115_114 : View := ⟨[0,3],c114⟩
private def p115_115 : View := ⟨[1,2,3],c115⟩
def b115 : List Nat := [833,326,834,839]
def t115 : List View := [p115_11,p115_100,p115_112,p115_114]
private theorem z115_0_16 : Good (check t115 p115_115) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok115 (g : Nat → Bool) : score [f011,f100,f112,f114] g ≤ eval f115 g :=
  by
    have h11 := convert b115 f011 p115_11 g (by decide +kernel) (same11 g)
    have h100 := convert b115 f100 p115_100 g (by decide +kernel) (same100 g)
    have h112 := convert b115 f112 p115_112 g (by decide +kernel) (same112 g)
    have h114 := convert b115 f114 p115_114 g (by decide +kernel) (same114 g)
    have h115 := convert b115 f115 p115_115 g (by decide +kernel) (same115 g)
    apply compactUpper b115 _ t115 f115 p115_115 g _ h115 (allRuns _ _ z115_0_16)
    change [eval f011 g,eval f100 g,eval f112 g,eval f114 g] = [get p115_11 (word b115 g),get p115_100 (word b115 g),get p115_112 (word b115 g),get p115_114 (word b115 g)]
    rw [h11, h100, h112, h114]

private def p116_75 : View := ⟨[0,3],c75⟩
private def p116_76 : View := ⟨[1,2,0,3],c76⟩
private def p116_116 : View := ⟨[1,2,3],c116⟩
def b116 : List Nat := [871,834,839,1858]
def t116 : List View := [p116_75,p116_76]
private theorem z116_0_16 : Good (check t116 p116_116) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok116 (g : Nat → Bool) : score [f075,f076] g ≤ eval f116 g :=
  by
    have h75 := convert b116 f075 p116_75 g (by decide +kernel) (same75 g)
    have h76 := convert b116 f076 p116_76 g (by decide +kernel) (same76 g)
    have h116 := convert b116 f116 p116_116 g (by decide +kernel) (same116 g)
    apply compactUpper b116 _ t116 f116 p116_116 g _ h116 (allRuns _ _ z116_0_16)
    change [eval f075 g,eval f076 g] = [get p116_75 (word b116 g),get p116_76 (word b116 g)]
    rw [h75, h76]

private def p117_116 : View := ⟨[1,2,0],c116⟩
private def p117_117 : View := ⟨[1,2],c117⟩
def b117 : List Nat := [1858,834,839]
def t117 : List View := [p117_116]
private theorem z117_0_8 : Good (check t117 p117_117) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok117 (g : Nat → Bool) : score [f116] g ≤ eval f117 g :=
  by
    have h116 := convert b117 f116 p117_116 g (by decide +kernel) (same116 g)
    have h117 := convert b117 f117 p117_117 g (by decide +kernel) (same117 g)
    apply compactUpper b117 _ t117 f117 p117_117 g _ h117 (allRuns _ _ z117_0_8)
    change [eval f116 g] = [get p117_116 (word b117 g)]
    rw [h116]

private def p118_12 : View := ⟨[0],c12⟩
private def p118_102 : View := ⟨[1,0],c102⟩
private def p118_115 : View := ⟨[1,0,2],c115⟩
private def p118_117 : View := ⟨[0,2],c117⟩
private def p118_118 : View := ⟨[1,2],c118⟩
def b118 : List Nat := [834,326,839]
def t118 : List View := [p118_12,p118_102,p118_115,p118_117]
private theorem z118_0_8 : Good (check t118 p118_118) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok118 (g : Nat → Bool) : score [f012,f102,f115,f117] g ≤ eval f118 g :=
  by
    have h12 := convert b118 f012 p118_12 g (by decide +kernel) (same12 g)
    have h102 := convert b118 f102 p118_102 g (by decide +kernel) (same102 g)
    have h115 := convert b118 f115 p118_115 g (by decide +kernel) (same115 g)
    have h117 := convert b118 f117 p118_117 g (by decide +kernel) (same117 g)
    have h118 := convert b118 f118 p118_118 g (by decide +kernel) (same118 g)
    apply compactUpper b118 _ t118 f118 p118_118 g _ h118 (allRuns _ _ z118_0_8)
    change [eval f012 g,eval f102 g,eval f115 g,eval f117 g] = [get p118_12 (word b118 g),get p118_102 (word b118 g),get p118_115 (word b118 g),get p118_117 (word b118 g)]
    rw [h12, h102, h115, h117]

private def p119_77 : View := ⟨[1,0,3],c77⟩
private def p119_78 : View := ⟨[1,2,0,3],c78⟩
private def p119_79 : View := ⟨[1,2,0,3],c79⟩
private def p119_83 : View := ⟨[0],c83⟩
private def p119_119 : View := ⟨[1,2,3],c119⟩
def b119 : List Nat := [1291,1280,1283,1344]
def t119 : List View := [p119_77,p119_78,p119_79,p119_83]
private theorem z119_0_16 : Good (check t119 p119_119) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok119 (g : Nat → Bool) : score [f077,f078,f079,f083] g ≤ eval f119 g :=
  by
    have h77 := convert b119 f077 p119_77 g (by decide +kernel) (same77 g)
    have h78 := convert b119 f078 p119_78 g (by decide +kernel) (same78 g)
    have h79 := convert b119 f079 p119_79 g (by decide +kernel) (same79 g)
    have h83 := convert b119 f083 p119_83 g (by decide +kernel) (same83 g)
    have h119 := convert b119 f119 p119_119 g (by decide +kernel) (same119 g)
    apply compactUpper b119 _ t119 f119 p119_119 g _ h119 (allRuns _ _ z119_0_16)
    change [eval f077 g,eval f078 g,eval f079 g,eval f083 g] = [get p119_77 (word b119 g),get p119_78 (word b119 g),get p119_79 (word b119 g),get p119_83 (word b119 g)]
    rw [h77, h78, h79, h83]

private def p120_119 : View := ⟨[1,2,0],c119⟩
private def p120_120 : View := ⟨[1,2],c120⟩
def b120 : List Nat := [1344,1280,1283]
def t120 : List View := [p120_119]
private theorem z120_0_8 : Good (check t120 p120_120) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok120 (g : Nat → Bool) : score [f119] g ≤ eval f120 g :=
  by
    have h119 := convert b120 f119 p120_119 g (by decide +kernel) (same119 g)
    have h120 := convert b120 f120 p120_120 g (by decide +kernel) (same120 g)
    apply compactUpper b120 _ t120 f120 p120_120 g _ h120 (allRuns _ _ z120_0_8)
    change [eval f119 g] = [get p120_119 (word b120 g)]
    rw [h119]

private def p121_7 : View := ⟨[0],c7⟩
private def p121_42 : View := ⟨[2,3,0,4],c42⟩
private def p121_94 : View := ⟨[1,0],c94⟩
private def p121_121 : View := ⟨[1,2,3,4],c121⟩
def b121 : List Nat := [271,13,256,263,1280]
def t121 : List View := [p121_7,p121_42,p121_94]
private theorem z121_0_32 : Good (check t121 p121_121) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok121 (g : Nat → Bool) : score [f007,f042,f094] g ≤ eval f121 g :=
  by
    have h7 := convert b121 f007 p121_7 g (by decide +kernel) (same7 g)
    have h42 := convert b121 f042 p121_42 g (by decide +kernel) (same42 g)
    have h94 := convert b121 f094 p121_94 g (by decide +kernel) (same94 g)
    have h121 := convert b121 f121 p121_121 g (by decide +kernel) (same121 g)
    apply compactUpper b121 _ t121 f121 p121_121 g _ h121 (allRuns _ _ z121_0_32)
    change [eval f007 g,eval f042 g,eval f094 g] = [get p121_7 (word b121 g),get p121_42 (word b121 g),get p121_94 (word b121 g)]
    rw [h7, h42, h94]

private def p122_41 : View := ⟨[2,0],c41⟩
private def p122_120 : View := ⟨[0,4],c120⟩
private def p122_121 : View := ⟨[1,2,3,0],c121⟩
private def p122_122 : View := ⟨[1,2,3,4],c122⟩
def b122 : List Nat := [1280,13,256,263,1283]
def t122 : List View := [p122_41,p122_120,p122_121]
private theorem z122_0_32 : Good (check t122 p122_122) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok122 (g : Nat → Bool) : score [f041,f120,f121] g ≤ eval f122 g :=
  by
    have h41 := convert b122 f041 p122_41 g (by decide +kernel) (same41 g)
    have h120 := convert b122 f120 p122_120 g (by decide +kernel) (same120 g)
    have h121 := convert b122 f121 p122_121 g (by decide +kernel) (same121 g)
    have h122 := convert b122 f122 p122_122 g (by decide +kernel) (same122 g)
    apply compactUpper b122 _ t122 f122 p122_122 g _ h122 (allRuns _ _ z122_0_32)
    change [eval f041 g,eval f120 g,eval f121 g] = [get p122_41 (word b122 g),get p122_120 (word b122 g),get p122_121 (word b122 g)]
    rw [h41, h120, h121]

end Spin491
