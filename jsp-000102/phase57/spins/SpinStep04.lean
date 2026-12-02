import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p131_74 : View := ⟨[1,0,3],c74⟩
private def p131_75 : View := ⟨[1,2,0,3],c75⟩
private def p131_131 : View := ⟨[1,2,3],c131⟩
def b131 : List Nat := [591,78,79,1102]
def t131 : List View := [p131_74,p131_75]
private theorem z131_0_16 : Good (check t131 p131_131) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok131 (g : Nat → Bool) : score [f074,f075] g ≤ eval f131 g :=
  by
    have h74 := convert b131 f074 p131_74 g (by decide +kernel) (same74 g)
    have h75 := convert b131 f075 p131_75 g (by decide +kernel) (same75 g)
    have h131 := convert b131 f131 p131_131 g (by decide +kernel) (same131 g)
    apply compactUpper b131 _ t131 f131 p131_131 g _ h131 (allRuns _ _ z131_0_16)
    change [eval f074 g,eval f075 g] = [get p131_74 (word b131 g),get p131_75 (word b131 g)]
    rw [h74, h75]

private def p132_78 : View := ⟨[1,3,0],c78⟩
private def p132_79 : View := ⟨[1,2,3,0],c79⟩
private def p132_132 : View := ⟨[1,2,3],c132⟩
def b132 : List Nat := [608,96,102,110]
def t132 : List View := [p132_78,p132_79]
private theorem z132_0_16 : Good (check t132 p132_132) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok132 (g : Nat → Bool) : score [f078,f079] g ≤ eval f132 g :=
  by
    have h78 := convert b132 f078 p132_78 g (by decide +kernel) (same78 g)
    have h79 := convert b132 f079 p132_79 g (by decide +kernel) (same79 g)
    have h132 := convert b132 f132 p132_132 g (by decide +kernel) (same132 g)
    apply compactUpper b132 _ t132 f132 p132_132 g _ h132 (allRuns _ _ z132_0_16)
    change [eval f078 g,eval f079 g] = [get p132_78 (word b132 g),get p132_79 (word b132 g)]
    rw [h78, h79]

private def p133_85 : View := ⟨[0,3],c85⟩
private def p133_86 : View := ⟨[1,0,2,3],c86⟩
private def p133_133 : View := ⟨[1,2,3],c133⟩
def b133 : List Nat := [1029,1027,1093,1283]
def t133 : List View := [p133_85,p133_86]
private theorem z133_0_16 : Good (check t133 p133_133) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok133 (g : Nat → Bool) : score [f085,f086] g ≤ eval f133 g :=
  by
    have h85 := convert b133 f085 p133_85 g (by decide +kernel) (same85 g)
    have h86 := convert b133 f086 p133_86 g (by decide +kernel) (same86 g)
    have h133 := convert b133 f133 p133_133 g (by decide +kernel) (same133 g)
    apply compactUpper b133 _ t133 f133 p133_133 g _ h133 (allRuns _ _ z133_0_16)
    change [eval f085 g,eval f086 g] = [get p133_85 (word b133 g),get p133_86 (word b133 g)]
    rw [h85, h86]

private def p134_133 : View := ⟨[1,2,0],c133⟩
private def p134_134 : View := ⟨[1,2],c134⟩
def b134 : List Nat := [1283,1027,1093]
def t134 : List View := [p134_133]
private theorem z134_0_8 : Good (check t134 p134_134) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok134 (g : Nat → Bool) : score [f133] g ≤ eval f134 g :=
  by
    have h133 := convert b134 f133 p134_133 g (by decide +kernel) (same133 g)
    have h134 := convert b134 f134 p134_134 g (by decide +kernel) (same134 g)
    apply compactUpper b134 _ t134 f134 p134_134 g _ h134 (allRuns _ _ z134_0_8)
    change [eval f133 g] = [get p134_133 (word b134 g)]
    rw [h133]

private def p135_87 : View := ⟨[0,3],c87⟩
private def p135_88 : View := ⟨[1,0,2,3],c88⟩
private def p135_135 : View := ⟨[1,2,3],c135⟩
def b135 : List Nat := [1030,1027,1094,1539]
def t135 : List View := [p135_87,p135_88]
private theorem z135_0_16 : Good (check t135 p135_135) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok135 (g : Nat → Bool) : score [f087,f088] g ≤ eval f135 g :=
  by
    have h87 := convert b135 f087 p135_87 g (by decide +kernel) (same87 g)
    have h88 := convert b135 f088 p135_88 g (by decide +kernel) (same88 g)
    have h135 := convert b135 f135 p135_135 g (by decide +kernel) (same135 g)
    apply compactUpper b135 _ t135 f135 p135_135 g _ h135 (allRuns _ _ z135_0_16)
    change [eval f087 g,eval f088 g] = [get p135_87 (word b135 g),get p135_88 (word b135 g)]
    rw [h87, h88]

private def p136_135 : View := ⟨[1,2,0],c135⟩
private def p136_136 : View := ⟨[1,2],c136⟩
def b136 : List Nat := [1539,1027,1094]
def t136 : List View := [p136_135]
private theorem z136_0_8 : Good (check t136 p136_136) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok136 (g : Nat → Bool) : score [f135] g ≤ eval f136 g :=
  by
    have h135 := convert b136 f135 p136_135 g (by decide +kernel) (same135 g)
    have h136 := convert b136 f136 p136_136 g (by decide +kernel) (same136 g)
    apply compactUpper b136 _ t136 f136 p136_136 g _ h136 (allRuns _ _ z136_0_8)
    change [eval f135 g] = [get p136_135 (word b136 g)]
    rw [h135]

private def p137_89 : View := ⟨[1,3,0],c89⟩
private def p137_90 : View := ⟨[1,2,3,0],c90⟩
private def p137_137 : View := ⟨[1,2,3],c137⟩
def b137 : List Nat := [1344,1088,1093,1101]
def t137 : List View := [p137_89,p137_90]
private theorem z137_0_16 : Good (check t137 p137_137) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok137 (g : Nat → Bool) : score [f089,f090] g ≤ eval f137 g :=
  by
    have h89 := convert b137 f089 p137_89 g (by decide +kernel) (same89 g)
    have h90 := convert b137 f090 p137_90 g (by decide +kernel) (same90 g)
    have h137 := convert b137 f137 p137_137 g (by decide +kernel) (same137 g)
    apply compactUpper b137 _ t137 f137 p137_137 g _ h137 (allRuns _ _ z137_0_16)
    change [eval f089 g,eval f090 g] = [get p137_89 (word b137 g),get p137_90 (word b137 g)]
    rw [h89, h90]

private def p138_93 : View := ⟨[0,3],c93⟩
private def p138_94 : View := ⟨[1,2,0,3],c94⟩
private def p138_138 : View := ⟨[1,2,3],c138⟩
def b138 : List Nat := [1350,1093,1094,1605]
def t138 : List View := [p138_93,p138_94]
private theorem z138_0_16 : Good (check t138 p138_138) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok138 (g : Nat → Bool) : score [f093,f094] g ≤ eval f138 g :=
  by
    have h93 := convert b138 f093 p138_93 g (by decide +kernel) (same93 g)
    have h94 := convert b138 f094 p138_94 g (by decide +kernel) (same94 g)
    have h138 := convert b138 f138 p138_138 g (by decide +kernel) (same138 g)
    apply compactUpper b138 _ t138 f138 p138_138 g _ h138 (allRuns _ _ z138_0_16)
    change [eval f093 g,eval f094 g] = [get p138_93 (word b138 g),get p138_94 (word b138 g)]
    rw [h93, h94]

end Spin401
