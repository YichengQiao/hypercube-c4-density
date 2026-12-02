import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p155_118 : View := ⟨[2,3,0],c118⟩
private def p155_154 : View := ⟨[1,3,4,5,0],c154⟩
private def p155_155 : View := ⟨[1,2,3,4,5],c155⟩
def b155 : List Nat := [1092,65,68,71,1088,1090]
def t155 : List View := [p155_118,p155_154]
private theorem z155_0_64 : Good (check t155 p155_155) 0 64 := fromRun _ _ _ (by decide +kernel)
theorem ok155 (g : Nat → Bool) : score [f118,f154] g ≤ eval f155 g :=
  by
    have h118 := convert b155 f118 p155_118 g (by decide +kernel) (same118 g)
    have h154 := convert b155 f154 p155_154 g (by decide +kernel) (same154 g)
    have h155 := convert b155 f155 p155_155 g (by decide +kernel) (same155 g)
    apply compactUpper b155 _ t155 f155 p155_155 g _ h155 (allRuns _ _ z155_0_64)
    change [eval f118 g,eval f154 g] = [get p155_118 (word b155 g),get p155_154 (word b155 g)]
    rw [h118, h154]

private def p156_54 : View := ⟨[5,0],c54⟩
private def p156_55 : View := ⟨[2,4,5,0],c55⟩
private def p156_155 : View := ⟨[1,3,4,6,0],c155⟩
private def p156_156 : View := ⟨[1,2,3,4,5,6],c156⟩
def b156 : List Nat := [1090,65,66,68,71,103,1088]
def t156 : List View := [p156_54,p156_55,p156_155]
private theorem z156_0_128 : Good (check t156 p156_156) 0 128 := fromRun _ _ _ (by decide +kernel)
theorem ok156 (g : Nat → Bool) : score [f054,f055,f155] g ≤ eval f156 g :=
  by
    have h54 := convert b156 f054 p156_54 g (by decide +kernel) (same54 g)
    have h55 := convert b156 f055 p156_55 g (by decide +kernel) (same55 g)
    have h155 := convert b156 f155 p156_155 g (by decide +kernel) (same155 g)
    have h156 := convert b156 f156 p156_156 g (by decide +kernel) (same156 g)
    apply compactUpper b156 _ t156 f156 p156_156 g _ h156 (allRuns _ _ z156_0_128)
    change [eval f054 g,eval f055 g,eval f155 g] = [get p156_54 (word b156 g),get p156_55 (word b156 g),get p156_155 (word b156 g)]
    rw [h54, h55, h155]

private def p157_12 : View := ⟨[0],c12⟩
private def p157_134 : View := ⟨[0,5],c134⟩
private def p157_136 : View := ⟨[0,6],c136⟩
private def p157_153 : View := ⟨[1,2,0,3,4],c153⟩
private def p157_157 : View := ⟨[1,2,3,4,5,6],c157⟩
def b157 : List Nat := [1027,3,71,1035,1088,1093,1094]
def t157 : List View := [p157_12,p157_134,p157_136,p157_153]
private theorem z157_0_128 : Good (check t157 p157_157) 0 128 := fromRun _ _ _ (by decide +kernel)
theorem ok157 (g : Nat → Bool) : score [f012,f134,f136,f153] g ≤ eval f157 g :=
  by
    have h12 := convert b157 f012 p157_12 g (by decide +kernel) (same12 g)
    have h134 := convert b157 f134 p157_134 g (by decide +kernel) (same134 g)
    have h136 := convert b157 f136 p157_136 g (by decide +kernel) (same136 g)
    have h153 := convert b157 f153 p157_153 g (by decide +kernel) (same153 g)
    have h157 := convert b157 f157 p157_157 g (by decide +kernel) (same157 g)
    apply compactUpper b157 _ t157 f157 p157_157 g _ h157 (allRuns _ _ z157_0_128)
    change [eval f012 g,eval f134 g,eval f136 g,eval f153 g] = [get p157_12 (word b157 g),get p157_134 (word b157 g),get p157_136 (word b157 g),get p157_153 (word b157 g)]
    rw [h12, h134, h136, h153]

private def p158_152 : View := ⟨[2,3,5,6,0],c152⟩
private def p158_156 : View := ⟨[1,2,3,4,0,7],c156⟩
private def p158_158 : View := ⟨[1,2,3,4,5,6,7],c158⟩
def b158 : List Nat := [103,65,66,68,71,96,97,1088]
def t158 : List View := [p158_152,p158_156]
private theorem z158_0_128 : Good (check t158 p158_158) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z158_128_128 : Good (check t158 p158_158) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z158_0_256 : Good (check t158 p158_158) 0 256 := joinRuns _ 0 128 128 z158_0_128 z158_128_128
theorem ok158 (g : Nat → Bool) : score [f152,f156] g ≤ eval f158 g :=
  by
    have h152 := convert b158 f152 p158_152 g (by decide +kernel) (same152 g)
    have h156 := convert b158 f156 p158_156 g (by decide +kernel) (same156 g)
    have h158 := convert b158 f158 p158_158 g (by decide +kernel) (same158 g)
    apply compactUpper b158 _ t158 f158 p158_158 g _ h158 (allRuns _ _ z158_0_256)
    change [eval f152 g,eval f156 g] = [get p158_152 (word b158 g),get p158_156 (word b158 g)]
    rw [h152, h156]

private def p159_2 : View := ⟨[0],c2⟩
private def p159_104 : View := ⟨[0,5],c104⟩
private def p159_106 : View := ⟨[0,6],c106⟩
private def p159_146 : View := ⟨[1,0,2,3,4],c146⟩
private def p159_159 : View := ⟨[1,2,3,4,5,6],c159⟩
def b159 : List Nat := [35,3,65,66,97,101,102]
def t159 : List View := [p159_2,p159_104,p159_106,p159_146]
private theorem z159_0_128 : Good (check t159 p159_159) 0 128 := fromRun _ _ _ (by decide +kernel)
theorem ok159 (g : Nat → Bool) : score [f002,f104,f106,f146] g ≤ eval f159 g :=
  by
    have h2 := convert b159 f002 p159_2 g (by decide +kernel) (same2 g)
    have h104 := convert b159 f104 p159_104 g (by decide +kernel) (same104 g)
    have h106 := convert b159 f106 p159_106 g (by decide +kernel) (same106 g)
    have h146 := convert b159 f146 p159_146 g (by decide +kernel) (same146 g)
    have h159 := convert b159 f159 p159_159 g (by decide +kernel) (same159 g)
    apply compactUpper b159 _ t159 f159 p159_159 g _ h159 (allRuns _ _ z159_0_128)
    change [eval f002 g,eval f104 g,eval f106 g,eval f146 g] = [get p159_2 (word b159 g),get p159_104 (word b159 g),get p159_106 (word b159 g),get p159_146 (word b159 g)]
    rw [h2, h104, h106, h146]

private def p160_95 : View := ⟨[1,2,0,4],c95⟩
private def p160_121 : View := ⟨[3,0,6],c121⟩
private def p160_122 : View := ⟨[0,5,7],c122⟩
private def p160_160 : View := ⟨[1,2,3,4,5,6,7],c160⟩
def b160 : List Nat := [69,3,64,66,70,71,101,1093]
def t160 : List View := [p160_95,p160_121,p160_122]
private theorem z160_0_128 : Good (check t160 p160_160) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z160_128_128 : Good (check t160 p160_160) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z160_0_256 : Good (check t160 p160_160) 0 256 := joinRuns _ 0 128 128 z160_0_128 z160_128_128
theorem ok160 (g : Nat → Bool) : score [f095,f121,f122] g ≤ eval f160 g :=
  by
    have h95 := convert b160 f095 p160_95 g (by decide +kernel) (same95 g)
    have h121 := convert b160 f121 p160_121 g (by decide +kernel) (same121 g)
    have h122 := convert b160 f122 p160_122 g (by decide +kernel) (same122 g)
    have h160 := convert b160 f160 p160_160 g (by decide +kernel) (same160 g)
    apply compactUpper b160 _ t160 f160 p160_160 g _ h160 (allRuns _ _ z160_0_256)
    change [eval f095 g,eval f121 g,eval f122 g] = [get p160_95 (word b160 g),get p160_121 (word b160 g),get p160_122 (word b160 g)]
    rw [h95, h121, h122]

private def p161_128 : View := ⟨[3,0,6],c128⟩
private def p161_129 : View := ⟨[0,4,8],c129⟩
private def p161_160 : View := ⟨[1,2,3,0,4,5,7],c160⟩
private def p161_161 : View := ⟨[1,2,3,4,5,6,7,8],c161⟩
def b161 : List Nat := [70,3,64,66,71,101,102,1093,1094]
def t161 : List View := [p161_128,p161_129,p161_160]
private theorem z161_0_128 : Good (check t161 p161_161) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z161_128_128 : Good (check t161 p161_161) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z161_256_128 : Good (check t161 p161_161) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z161_384_128 : Good (check t161 p161_161) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z161_0_256 : Good (check t161 p161_161) 0 256 := joinRuns _ 0 128 128 z161_0_128 z161_128_128
private theorem z161_256_256 : Good (check t161 p161_161) 256 256 := joinRuns _ 256 128 128 z161_256_128 z161_384_128
private theorem z161_0_512 : Good (check t161 p161_161) 0 512 := joinRuns _ 0 256 256 z161_0_256 z161_256_256
theorem ok161 (g : Nat → Bool) : score [f128,f129,f160] g ≤ eval f161 g :=
  by
    have h128 := convert b161 f128 p161_128 g (by decide +kernel) (same128 g)
    have h129 := convert b161 f129 p161_129 g (by decide +kernel) (same129 g)
    have h160 := convert b161 f160 p161_160 g (by decide +kernel) (same160 g)
    have h161 := convert b161 f161 p161_161 g (by decide +kernel) (same161 g)
    apply compactUpper b161 _ t161 f161 p161_161 g _ h161 (allRuns _ _ z161_0_512)
    change [eval f128 g,eval f129 g,eval f160 g] = [get p161_128 (word b161 g),get p161_129 (word b161 g),get p161_160 (word b161 g)]
    rw [h128, h129, h160]

private def p162_147 : View := ⟨[2,4,5,0],c147⟩
private def p162_157 : View := ⟨[1,3,0,6,7,8],c157⟩
private def p162_162 : View := ⟨[1,2,3,4,5,6,7,8],c162⟩
def b162 : List Nat := [1035,3,64,71,77,78,1088,1093,1094]
def t162 : List View := [p162_147,p162_157]
private theorem z162_0_128 : Good (check t162 p162_162) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z162_128_128 : Good (check t162 p162_162) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z162_256_128 : Good (check t162 p162_162) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z162_384_128 : Good (check t162 p162_162) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z162_0_256 : Good (check t162 p162_162) 0 256 := joinRuns _ 0 128 128 z162_0_128 z162_128_128
private theorem z162_256_256 : Good (check t162 p162_162) 256 256 := joinRuns _ 256 128 128 z162_256_128 z162_384_128
private theorem z162_0_512 : Good (check t162 p162_162) 0 512 := joinRuns _ 0 256 256 z162_0_256 z162_256_256
theorem ok162 (g : Nat → Bool) : score [f147,f157] g ≤ eval f162 g :=
  by
    have h147 := convert b162 f147 p162_147 g (by decide +kernel) (same147 g)
    have h157 := convert b162 f157 p162_157 g (by decide +kernel) (same157 g)
    have h162 := convert b162 f162 p162_162 g (by decide +kernel) (same162 g)
    apply compactUpper b162 _ t162 f162 p162_162 g _ h162 (allRuns _ _ z162_0_512)
    change [eval f147 g,eval f157 g] = [get p162_147 (word b162 g),get p162_157 (word b162 g)]
    rw [h147, h157]

end Spin401
