import L81SpinTables

namespace Spin491
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p131_0 : View := ⟨[0],c0⟩
private def p131_84 : View := ⟨[0,1,3],c84⟩
private def p131_85 : View := ⟨[0,2,4],c85⟩
private def p131_89 : View := ⟨[0,5],c89⟩
private def p131_91 : View := ⟨[0,6],c91⟩
private def p131_125 : View := ⟨[0,4,5,6,7],c125⟩
private def p131_131 : View := ⟨[1,2,3,4,5,6,7],c131⟩
def b131 : List Nat := [5,13,69,256,259,262,263,324]
def t131 : List View := [p131_0,p131_84,p131_85,p131_89,p131_91,p131_125]
private theorem z131_0_128 : Good (check t131 p131_131) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z131_128_128 : Good (check t131 p131_131) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z131_0_256 : Good (check t131 p131_131) 0 256 := joinRuns _ 0 128 128 z131_0_128 z131_128_128
theorem ok131 (g : Nat → Bool) : score [f000,f084,f085,f089,f091,f125] g ≤ eval f131 g :=
  by
    have h0 := convert b131 f000 p131_0 g (by decide +kernel) (same0 g)
    have h84 := convert b131 f084 p131_84 g (by decide +kernel) (same84 g)
    have h85 := convert b131 f085 p131_85 g (by decide +kernel) (same85 g)
    have h89 := convert b131 f089 p131_89 g (by decide +kernel) (same89 g)
    have h91 := convert b131 f091 p131_91 g (by decide +kernel) (same91 g)
    have h125 := convert b131 f125 p131_125 g (by decide +kernel) (same125 g)
    have h131 := convert b131 f131 p131_131 g (by decide +kernel) (same131 g)
    apply compactUpper b131 _ t131 f131 p131_131 g _ h131 (allRuns _ _ z131_0_256)
    change [eval f000 g,eval f084 g,eval f085 g,eval f089 g,eval f091 g,eval f125 g] = [get p131_0 (word b131 g),get p131_84 (word b131 g),get p131_85 (word b131 g),get p131_89 (word b131 g),get p131_91 (word b131 g),get p131_125 (word b131 g)]
    rw [h0, h84, h85, h89, h91, h125]

private def p132_6 : View := ⟨[0],c6⟩
private def p132_37 : View := ⟨[3,4,0,6],c37⟩
private def p132_38 : View := ⟨[3,4,0,6],c38⟩
private def p132_123 : View := ⟨[1,2,0,6],c123⟩
private def p132_124 : View := ⟨[3,5,0,7],c124⟩
private def p132_132 : View := ⟨[1,2,3,4,5,6,7],c132⟩
def b132 : List Nat := [267,13,69,256,259,262,320,334]
def t132 : List View := [p132_6,p132_37,p132_38,p132_123,p132_124]
private theorem z132_0_128 : Good (check t132 p132_132) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z132_128_128 : Good (check t132 p132_132) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z132_0_256 : Good (check t132 p132_132) 0 256 := joinRuns _ 0 128 128 z132_0_128 z132_128_128
theorem ok132 (g : Nat → Bool) : score [f006,f037,f038,f123,f124] g ≤ eval f132 g :=
  by
    have h6 := convert b132 f006 p132_6 g (by decide +kernel) (same6 g)
    have h37 := convert b132 f037 p132_37 g (by decide +kernel) (same37 g)
    have h38 := convert b132 f038 p132_38 g (by decide +kernel) (same38 g)
    have h123 := convert b132 f123 p132_123 g (by decide +kernel) (same123 g)
    have h124 := convert b132 f124 p132_124 g (by decide +kernel) (same124 g)
    have h132 := convert b132 f132 p132_132 g (by decide +kernel) (same132 g)
    apply compactUpper b132 _ t132 f132 p132_132 g _ h132 (allRuns _ _ z132_0_256)
    change [eval f006 g,eval f037 g,eval f038 g,eval f123 g,eval f124 g] = [get p132_6 (word b132 g),get p132_37 (word b132 g),get p132_38 (word b132 g),get p132_123 (word b132 g),get p132_124 (word b132 g)]
    rw [h6, h37, h38, h123, h124]

private def p133_1 : View := ⟨[0],c1⟩
private def p133_122 : View := ⟨[0,2,5,9],c122⟩
private def p133_131 : View := ⟨[0,1,2,3,4,5,7],c131⟩
private def p133_132 : View := ⟨[0,1,2,3,4,6,8],c132⟩
private def p133_133 : View := ⟨[1,2,3,4,5,6,7,8,9],c133⟩
def b133 : List Nat := [13,69,256,259,262,263,320,324,334,1283]
def t133 : List View := [p133_1,p133_122,p133_131,p133_132]
private theorem z133_0_128 : Good (check t133 p133_133) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z133_128_128 : Good (check t133 p133_133) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z133_256_128 : Good (check t133 p133_133) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z133_384_128 : Good (check t133 p133_133) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z133_512_128 : Good (check t133 p133_133) 512 128 := fromRun _ _ _ (by decide +kernel)
private theorem z133_640_128 : Good (check t133 p133_133) 640 128 := fromRun _ _ _ (by decide +kernel)
private theorem z133_768_128 : Good (check t133 p133_133) 768 128 := fromRun _ _ _ (by decide +kernel)
private theorem z133_896_128 : Good (check t133 p133_133) 896 128 := fromRun _ _ _ (by decide +kernel)
private theorem z133_0_256 : Good (check t133 p133_133) 0 256 := joinRuns _ 0 128 128 z133_0_128 z133_128_128
private theorem z133_256_256 : Good (check t133 p133_133) 256 256 := joinRuns _ 256 128 128 z133_256_128 z133_384_128
private theorem z133_512_256 : Good (check t133 p133_133) 512 256 := joinRuns _ 512 128 128 z133_512_128 z133_640_128
private theorem z133_768_256 : Good (check t133 p133_133) 768 256 := joinRuns _ 768 128 128 z133_768_128 z133_896_128
private theorem z133_0_512 : Good (check t133 p133_133) 0 512 := joinRuns _ 0 256 256 z133_0_256 z133_256_256
private theorem z133_512_512 : Good (check t133 p133_133) 512 512 := joinRuns _ 512 256 256 z133_512_256 z133_768_256
private theorem z133_0_1024 : Good (check t133 p133_133) 0 1024 := joinRuns _ 0 512 512 z133_0_512 z133_512_512
theorem ok133 (g : Nat → Bool) : score [f001,f122,f131,f132] g ≤ eval f133 g :=
  by
    have h1 := convert b133 f001 p133_1 g (by decide +kernel) (same1 g)
    have h122 := convert b133 f122 p133_122 g (by decide +kernel) (same122 g)
    have h131 := convert b133 f131 p133_131 g (by decide +kernel) (same131 g)
    have h132 := convert b133 f132 p133_132 g (by decide +kernel) (same132 g)
    have h133 := convert b133 f133 p133_133 g (by decide +kernel) (same133 g)
    apply compactUpper b133 _ t133 f133 p133_133 g _ h133 (allRuns _ _ z133_0_1024)
    change [eval f001 g,eval f122 g,eval f131 g,eval f132 g] = [get p133_1 (word b133 g),get p133_122 (word b133 g),get p133_131 (word b133 g),get p133_132 (word b133 g)]
    rw [h1, h122, h131, h132]

private def p134_36 : View := ⟨[0,2,5],c36⟩
private def p134_133 : View := ⟨[1,0,2,3,4,5,6,7,8],c133⟩
private def p134_134 : View := ⟨[1,2,3,4,5,6,7,8],c134⟩
def b134 : List Nat := [256,69,259,262,263,320,324,334,1283]
def t134 : List View := [p134_36,p134_133]
private theorem z134_0_128 : Good (check t134 p134_134) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z134_128_128 : Good (check t134 p134_134) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z134_256_128 : Good (check t134 p134_134) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z134_384_128 : Good (check t134 p134_134) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z134_0_256 : Good (check t134 p134_134) 0 256 := joinRuns _ 0 128 128 z134_0_128 z134_128_128
private theorem z134_256_256 : Good (check t134 p134_134) 256 256 := joinRuns _ 256 128 128 z134_256_128 z134_384_128
private theorem z134_0_512 : Good (check t134 p134_134) 0 512 := joinRuns _ 0 256 256 z134_0_256 z134_256_256
theorem ok134 (g : Nat → Bool) : score [f036,f133] g ≤ eval f134 g :=
  by
    have h36 := convert b134 f036 p134_36 g (by decide +kernel) (same36 g)
    have h133 := convert b134 f133 p134_133 g (by decide +kernel) (same133 g)
    have h134 := convert b134 f134 p134_134 g (by decide +kernel) (same134 g)
    apply compactUpper b134 _ t134 f134 p134_134 g _ h134 (allRuns _ _ z134_0_512)
    change [eval f036 g,eval f133 g] = [get p134_36 (word b134 g),get p134_133 (word b134 g)]
    rw [h36, h133]

private def p135_69 : View := ⟨[5,0,8],c69⟩
private def p135_129 : View := ⟨[3,4,5,0,7,8],c129⟩
private def p135_130 : View := ⟨[1,2,0,6,7,8],c130⟩
private def p135_135 : View := ⟨[1,2,3,4,5,6,7,8],c135⟩
def b135 : List Nat := [775,262,263,326,327,771,1283,1350,1795]
def t135 : List View := [p135_69,p135_129,p135_130]
private theorem z135_0_128 : Good (check t135 p135_135) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z135_128_128 : Good (check t135 p135_135) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z135_256_128 : Good (check t135 p135_135) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z135_384_128 : Good (check t135 p135_135) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z135_0_256 : Good (check t135 p135_135) 0 256 := joinRuns _ 0 128 128 z135_0_128 z135_128_128
private theorem z135_256_256 : Good (check t135 p135_135) 256 256 := joinRuns _ 256 128 128 z135_256_128 z135_384_128
private theorem z135_0_512 : Good (check t135 p135_135) 0 512 := joinRuns _ 0 256 256 z135_0_256 z135_256_256
theorem ok135 (g : Nat → Bool) : score [f069,f129,f130] g ≤ eval f135 g :=
  by
    have h69 := convert b135 f069 p135_69 g (by decide +kernel) (same69 g)
    have h129 := convert b135 f129 p135_129 g (by decide +kernel) (same129 g)
    have h130 := convert b135 f130 p135_130 g (by decide +kernel) (same130 g)
    have h135 := convert b135 f135 p135_135 g (by decide +kernel) (same135 g)
    apply compactUpper b135 _ t135 f135 p135_135 g _ h135 (allRuns _ _ z135_0_512)
    change [eval f069 g,eval f129 g,eval f130 g] = [get p135_69 (word b135 g),get p135_129 (word b135 g),get p135_130 (word b135 g)]
    rw [h69, h129, h130]

private def p136_67 : View := ⟨[4,0],c67⟩
private def p136_135 : View := ⟨[1,2,3,4,5,6,0,7],c135⟩
private def p136_136 : View := ⟨[1,2,3,4,5,6,7],c136⟩
def b136 : List Nat := [1350,262,263,326,327,771,1283,1795]
def t136 : List View := [p136_67,p136_135]
private theorem z136_0_128 : Good (check t136 p136_136) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z136_128_128 : Good (check t136 p136_136) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z136_0_256 : Good (check t136 p136_136) 0 256 := joinRuns _ 0 128 128 z136_0_128 z136_128_128
theorem ok136 (g : Nat → Bool) : score [f067,f135] g ≤ eval f136 g :=
  by
    have h67 := convert b136 f067 p136_67 g (by decide +kernel) (same67 g)
    have h135 := convert b136 f135 p136_135 g (by decide +kernel) (same135 g)
    have h136 := convert b136 f136 p136_136 g (by decide +kernel) (same136 g)
    apply compactUpper b136 _ t136 f136 p136_136 g _ h136 (allRuns _ _ z136_0_256)
    change [eval f067 g,eval f135 g] = [get p136_67 (word b136 g),get p136_135 (word b136 g)]
    rw [h67, h135]

private def p137_136 : View := ⟨[1,2,3,4,5,6,0],c136⟩
private def p137_137 : View := ⟨[1,2,3,4,5,6],c137⟩
def b137 : List Nat := [1795,262,263,326,327,771,1283]
def t137 : List View := [p137_136]
private theorem z137_0_128 : Good (check t137 p137_137) 0 128 := fromRun _ _ _ (by decide +kernel)
theorem ok137 (g : Nat → Bool) : score [f136] g ≤ eval f137 g :=
  by
    have h136 := convert b137 f136 p137_136 g (by decide +kernel) (same136 g)
    have h137 := convert b137 f137 p137_137 g (by decide +kernel) (same137 g)
    apply compactUpper b137 _ t137 f137 p137_137 g _ h137 (allRuns _ _ z137_0_128)
    change [eval f136 g] = [get p137_136 (word b137 g)]
    rw [h136]

private def p138_47 : View := ⟨[1,0],c47⟩
private def p138_48 : View := ⟨[1,3,0,6],c48⟩
private def p138_137 : View := ⟨[2,3,4,0,5,6],c137⟩
private def p138_138 : View := ⟨[1,2,3,4,5,6],c138⟩
def b138 : List Nat := [327,259,262,263,326,771,1283]
def t138 : List View := [p138_47,p138_48,p138_137]
private theorem z138_0_128 : Good (check t138 p138_138) 0 128 := fromRun _ _ _ (by decide +kernel)
theorem ok138 (g : Nat → Bool) : score [f047,f048,f137] g ≤ eval f138 g :=
  by
    have h47 := convert b138 f047 p138_47 g (by decide +kernel) (same47 g)
    have h48 := convert b138 f048 p138_48 g (by decide +kernel) (same48 g)
    have h137 := convert b138 f137 p138_137 g (by decide +kernel) (same137 g)
    have h138 := convert b138 f138 p138_138 g (by decide +kernel) (same138 g)
    apply compactUpper b138 _ t138 f138 p138_138 g _ h138 (allRuns _ _ z138_0_128)
    change [eval f047 g,eval f048 g,eval f137 g] = [get p138_47 (word b138 g),get p138_48 (word b138 g),get p138_137 (word b138 g)]
    rw [h47, h48, h137]

end Spin491
