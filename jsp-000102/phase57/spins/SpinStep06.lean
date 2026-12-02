import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p147_26 : View := ⟨[0,4],c26⟩
private def p147_27 : View := ⟨[0,4],c27⟩
private def p147_141 : View := ⟨[0,1,2,3],c141⟩
private def p147_147 : View := ⟨[1,2,3,4],c147⟩
def b147 : List Nat := [11,64,77,78,1035]
def t147 : List View := [p147_26,p147_27,p147_141]
private theorem z147_0_32 : Good (check t147 p147_147) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok147 (g : Nat → Bool) : score [f026,f027,f141] g ≤ eval f147 g :=
  by
    have h26 := convert b147 f026 p147_26 g (by decide +kernel) (same26 g)
    have h27 := convert b147 f027 p147_27 g (by decide +kernel) (same27 g)
    have h141 := convert b147 f141 p147_141 g (by decide +kernel) (same141 g)
    have h147 := convert b147 f147 p147_147 g (by decide +kernel) (same147 g)
    apply compactUpper b147 _ t147 f147 p147_147 g _ h147 (allRuns _ _ z147_0_32)
    change [eval f026 g,eval f027 g,eval f141 g] = [get p147_26 (word b147 g),get p147_27 (word b147 g),get p147_141 (word b147 g)]
    rw [h26, h27, h141]

private def p148_123 : View := ⟨[1,2,0],c123⟩
private def p148_125 : View := ⟨[3,4,0],c125⟩
private def p148_148 : View := ⟨[1,2,3,4],c148⟩
def b148 : List Nat := [109,74,77,96,101]
def t148 : List View := [p148_123,p148_125]
private theorem z148_0_32 : Good (check t148 p148_148) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok148 (g : Nat → Bool) : score [f123,f125] g ≤ eval f148 g :=
  by
    have h123 := convert b148 f123 p148_123 g (by decide +kernel) (same123 g)
    have h125 := convert b148 f125 p148_125 g (by decide +kernel) (same125 g)
    have h148 := convert b148 f148 p148_148 g (by decide +kernel) (same148 g)
    apply compactUpper b148 _ t148 f148 p148_148 g _ h148 (allRuns _ _ z148_0_32)
    change [eval f123 g,eval f125 g] = [get p148_123 (word b148 g),get p148_125 (word b148 g)]
    rw [h123, h125]

private def p149_130 : View := ⟨[1,2,0],c130⟩
private def p149_132 : View := ⟨[3,4,0],c132⟩
private def p149_149 : View := ⟨[1,2,3,4],c149⟩
def b149 : List Nat := [110,74,78,96,102]
def t149 : List View := [p149_130,p149_132]
private theorem z149_0_32 : Good (check t149 p149_149) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok149 (g : Nat → Bool) : score [f130,f132] g ≤ eval f149 g :=
  by
    have h130 := convert b149 f130 p149_130 g (by decide +kernel) (same130 g)
    have h132 := convert b149 f132 p149_132 g (by decide +kernel) (same132 g)
    have h149 := convert b149 f149 p149_149 g (by decide +kernel) (same149 g)
    apply compactUpper b149 _ t149 f149 p149_149 g _ h149 (allRuns _ _ z149_0_32)
    change [eval f130 g,eval f132 g] = [get p149_130 (word b149 g),get p149_132 (word b149 g)]
    rw [h130, h132]

private def p150_124 : View := ⟨[1,2,0],c124⟩
private def p150_137 : View := ⟨[3,4,0],c137⟩
private def p150_150 : View := ⟨[1,2,3,4],c150⟩
def b150 : List Nat := [1101,77,79,1088,1093]
def t150 : List View := [p150_124,p150_137]
private theorem z150_0_32 : Good (check t150 p150_150) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok150 (g : Nat → Bool) : score [f124,f137] g ≤ eval f150 g :=
  by
    have h124 := convert b150 f124 p150_124 g (by decide +kernel) (same124 g)
    have h137 := convert b150 f137 p150_137 g (by decide +kernel) (same137 g)
    have h150 := convert b150 f150 p150_150 g (by decide +kernel) (same150 g)
    apply compactUpper b150 _ t150 f150 p150_150 g _ h150 (allRuns _ _ z150_0_32)
    change [eval f124 g,eval f137 g] = [get p150_124 (word b150 g),get p150_137 (word b150 g)]
    rw [h124, h137]

private def p151_131 : View := ⟨[1,2,0],c131⟩
private def p151_140 : View := ⟨[3,4,0],c140⟩
private def p151_151 : View := ⟨[1,2,3,4],c151⟩
def b151 : List Nat := [1102,78,79,1088,1094]
def t151 : List View := [p151_131,p151_140]
private theorem z151_0_32 : Good (check t151 p151_151) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok151 (g : Nat → Bool) : score [f131,f140] g ≤ eval f151 g :=
  by
    have h131 := convert b151 f131 p151_131 g (by decide +kernel) (same131 g)
    have h140 := convert b151 f140 p151_140 g (by decide +kernel) (same140 g)
    have h151 := convert b151 f151 p151_151 g (by decide +kernel) (same151 g)
    apply compactUpper b151 _ t151 f151 p151_151 g _ h151 (allRuns _ _ z151_0_32)
    change [eval f131 g,eval f140 g] = [get p151_131 (word b151 g),get p151_140 (word b151 g)]
    rw [h131, h140]

private def p152_97 : View := ⟨[3,4,0,5],c97⟩
private def p152_117 : View := ⟨[1,2,0],c117⟩
private def p152_152 : View := ⟨[1,2,3,4,5],c152⟩
def b152 : List Nat := [100,66,68,96,97,103]
def t152 : List View := [p152_97,p152_117]
private theorem z152_0_64 : Good (check t152 p152_152) 0 64 := fromRun _ _ _ (by decide +kernel)
theorem ok152 (g : Nat → Bool) : score [f097,f117] g ≤ eval f152 g :=
  by
    have h97 := convert b152 f097 p152_97 g (by decide +kernel) (same97 g)
    have h117 := convert b152 f117 p152_117 g (by decide +kernel) (same117 g)
    have h152 := convert b152 f152 p152_152 g (by decide +kernel) (same152 g)
    apply compactUpper b152 _ t152 f152 p152_152 g _ h152 (allRuns _ _ z152_0_64)
    change [eval f097 g,eval f117 g] = [get p152_97 (word b152 g),get p152_117 (word b152 g)]
    rw [h97, h117]

private def p153_82 : View := ⟨[0,4,5],c82⟩
private def p153_83 : View := ⟨[0,3,4,5],c83⟩
private def p153_84 : View := ⟨[0,3,4,5],c84⟩
private def p153_142 : View := ⟨[1,2,0,3],c142⟩
private def p153_153 : View := ⟨[1,2,3,4,5],c153⟩
def b153 : List Nat := [1024,3,71,1027,1035,1088]
def t153 : List View := [p153_82,p153_83,p153_84,p153_142]
private theorem z153_0_64 : Good (check t153 p153_153) 0 64 := fromRun _ _ _ (by decide +kernel)
theorem ok153 (g : Nat → Bool) : score [f082,f083,f084,f142] g ≤ eval f153 g :=
  by
    have h82 := convert b153 f082 p153_82 g (by decide +kernel) (same82 g)
    have h83 := convert b153 f083 p153_83 g (by decide +kernel) (same83 g)
    have h84 := convert b153 f084 p153_84 g (by decide +kernel) (same84 g)
    have h142 := convert b153 f142 p153_142 g (by decide +kernel) (same142 g)
    have h153 := convert b153 f153 p153_153 g (by decide +kernel) (same153 g)
    apply compactUpper b153 _ t153 f153 p153_153 g _ h153 (allRuns _ _ z153_0_64)
    change [eval f082 g,eval f083 g,eval f084 g,eval f142 g] = [get p153_82 (word b153 g),get p153_83 (word b153 g),get p153_84 (word b153 g),get p153_142 (word b153 g)]
    rw [h82, h83, h84, h142]

private def p154_98 : View := ⟨[3,0,4,5],c98⟩
private def p154_111 : View := ⟨[1,2,0],c111⟩
private def p154_154 : View := ⟨[1,2,3,4,5],c154⟩
def b154 : List Nat := [1089,65,71,1088,1090,1092]
def t154 : List View := [p154_98,p154_111]
private theorem z154_0_64 : Good (check t154 p154_154) 0 64 := fromRun _ _ _ (by decide +kernel)
theorem ok154 (g : Nat → Bool) : score [f098,f111] g ≤ eval f154 g :=
  by
    have h98 := convert b154 f098 p154_98 g (by decide +kernel) (same98 g)
    have h111 := convert b154 f111 p154_111 g (by decide +kernel) (same111 g)
    have h154 := convert b154 f154 p154_154 g (by decide +kernel) (same154 g)
    apply compactUpper b154 _ t154 f154 p154_154 g _ h154 (allRuns _ _ z154_0_64)
    change [eval f098 g,eval f111 g] = [get p154_98 (word b154 g),get p154_111 (word b154 g)]
    rw [h98, h111]

end Spin401
