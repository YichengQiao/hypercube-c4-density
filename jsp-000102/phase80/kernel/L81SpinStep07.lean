import L81SpinTables

namespace Spin491
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p139_2 : View := ⟨[0],c2⟩
private def p139_97 : View := ⟨[0,5],c97⟩
private def p139_128 : View := ⟨[0,4,5,6,7,8],c128⟩
private def p139_134 : View := ⟨[0,1,2,3,4,5,7,9],c134⟩
private def p139_139 : View := ⟨[1,2,3,4,5,6,7,8,9],c139⟩
def b139 : List Nat := [69,259,262,263,320,324,326,334,771,1283]
def t139 : List View := [p139_2,p139_97,p139_128,p139_134]
private theorem z139_0_128 : Good (check t139 p139_139) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z139_128_128 : Good (check t139 p139_139) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z139_256_128 : Good (check t139 p139_139) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z139_384_128 : Good (check t139 p139_139) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z139_512_128 : Good (check t139 p139_139) 512 128 := fromRun _ _ _ (by decide +kernel)
private theorem z139_640_128 : Good (check t139 p139_139) 640 128 := fromRun _ _ _ (by decide +kernel)
private theorem z139_768_128 : Good (check t139 p139_139) 768 128 := fromRun _ _ _ (by decide +kernel)
private theorem z139_896_128 : Good (check t139 p139_139) 896 128 := fromRun _ _ _ (by decide +kernel)
private theorem z139_0_256 : Good (check t139 p139_139) 0 256 := joinRuns _ 0 128 128 z139_0_128 z139_128_128
private theorem z139_256_256 : Good (check t139 p139_139) 256 256 := joinRuns _ 256 128 128 z139_256_128 z139_384_128
private theorem z139_512_256 : Good (check t139 p139_139) 512 256 := joinRuns _ 512 128 128 z139_512_128 z139_640_128
private theorem z139_768_256 : Good (check t139 p139_139) 768 256 := joinRuns _ 768 128 128 z139_768_128 z139_896_128
private theorem z139_0_512 : Good (check t139 p139_139) 0 512 := joinRuns _ 0 256 256 z139_0_256 z139_256_256
private theorem z139_512_512 : Good (check t139 p139_139) 512 512 := joinRuns _ 512 256 256 z139_512_256 z139_768_256
private theorem z139_0_1024 : Good (check t139 p139_139) 0 1024 := joinRuns _ 0 512 512 z139_0_512 z139_512_512
theorem ok139 (g : Nat → Bool) : score [f002,f097,f128,f134] g ≤ eval f139 g :=
  by
    have h2 := convert b139 f002 p139_2 g (by decide +kernel) (same2 g)
    have h97 := convert b139 f097 p139_97 g (by decide +kernel) (same97 g)
    have h128 := convert b139 f128 p139_128 g (by decide +kernel) (same128 g)
    have h134 := convert b139 f134 p139_134 g (by decide +kernel) (same134 g)
    have h139 := convert b139 f139 p139_139 g (by decide +kernel) (same139 g)
    apply compactUpper b139 _ t139 f139 p139_139 g _ h139 (allRuns _ _ z139_0_1024)
    change [eval f002 g,eval f097 g,eval f128 g,eval f134 g] = [get p139_2 (word b139 g),get p139_97 (word b139 g),get p139_128 (word b139 g),get p139_134 (word b139 g)]
    rw [h2, h97, h128, h134]

private def p140_45 : View := ⟨[0,7],c45⟩
private def p140_46 : View := ⟨[0,7],c46⟩
private def p140_138 : View := ⟨[0,1,2,5,7,8],c138⟩
private def p140_139 : View := ⟨[0,1,2,3,4,5,6,7,8],c139⟩
private def p140_140 : View := ⟨[1,2,3,4,5,6,7,8],c140⟩
def b140 : List Nat := [259,262,263,320,324,326,334,771,1283]
def t140 : List View := [p140_45,p140_46,p140_138,p140_139]
private theorem z140_0_128 : Good (check t140 p140_140) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z140_128_128 : Good (check t140 p140_140) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z140_256_128 : Good (check t140 p140_140) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z140_384_128 : Good (check t140 p140_140) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z140_0_256 : Good (check t140 p140_140) 0 256 := joinRuns _ 0 128 128 z140_0_128 z140_128_128
private theorem z140_256_256 : Good (check t140 p140_140) 256 256 := joinRuns _ 256 128 128 z140_256_128 z140_384_128
private theorem z140_0_512 : Good (check t140 p140_140) 0 512 := joinRuns _ 0 256 256 z140_0_256 z140_256_256
theorem ok140 (g : Nat → Bool) : score [f045,f046,f138,f139] g ≤ eval f140 g :=
  by
    have h45 := convert b140 f045 p140_45 g (by decide +kernel) (same45 g)
    have h46 := convert b140 f046 p140_46 g (by decide +kernel) (same46 g)
    have h138 := convert b140 f138 p140_138 g (by decide +kernel) (same138 g)
    have h139 := convert b140 f139 p140_139 g (by decide +kernel) (same139 g)
    have h140 := convert b140 f140 p140_140 g (by decide +kernel) (same140 g)
    apply compactUpper b140 _ t140 f140 p140_140 g _ h140 (allRuns _ _ z140_0_512)
    change [eval f045 g,eval f046 g,eval f138 g,eval f139 g] = [get p140_45 (word b140 g),get p140_46 (word b140 g),get p140_138 (word b140 g),get p140_139 (word b140 g)]
    rw [h45, h46, h138, h139]

private def p141_4 : View := ⟨[0],c4⟩
private def p141_140 : View := ⟨[0,1,2,3,4,5,6,7],c140⟩
private def p141_141 : View := ⟨[1,2,3,4,5,6,7],c141⟩
def b141 : List Nat := [262,263,320,324,326,334,771,1283]
def t141 : List View := [p141_4,p141_140]
private theorem z141_0_128 : Good (check t141 p141_141) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z141_128_128 : Good (check t141 p141_141) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z141_0_256 : Good (check t141 p141_141) 0 256 := joinRuns _ 0 128 128 z141_0_128 z141_128_128
theorem ok141 (g : Nat → Bool) : score [f004,f140] g ≤ eval f141 g :=
  by
    have h4 := convert b141 f004 p141_4 g (by decide +kernel) (same4 g)
    have h140 := convert b141 f140 p141_140 g (by decide +kernel) (same140 g)
    have h141 := convert b141 f141 p141_141 g (by decide +kernel) (same141 g)
    apply compactUpper b141 _ t141 f141 p141_141 g _ h141 (allRuns _ _ z141_0_256)
    change [eval f004 g,eval f140 g] = [get p141_4 (word b141 g),get p141_140 (word b141 g)]
    rw [h4, h140]

private def p142_5 : View := ⟨[0],c5⟩
private def p142_141 : View := ⟨[0,1,2,3,4,5,6],c141⟩
private def p142_142 : View := ⟨[1,2,3,4,5,6],c142⟩
def b142 : List Nat := [263,320,324,326,334,771,1283]
def t142 : List View := [p142_5,p142_141]
private theorem z142_0_128 : Good (check t142 p142_142) 0 128 := fromRun _ _ _ (by decide +kernel)
theorem ok142 (g : Nat → Bool) : score [f005,f141] g ≤ eval f142 g :=
  by
    have h5 := convert b142 f005 p142_5 g (by decide +kernel) (same5 g)
    have h141 := convert b142 f141 p142_141 g (by decide +kernel) (same141 g)
    have h142 := convert b142 f142 p142_142 g (by decide +kernel) (same142 g)
    apply compactUpper b142 _ t142 f142 p142_142 g _ h142 (allRuns _ _ z142_0_128)
    change [eval f005 g,eval f141 g] = [get p142_5 (word b142 g),get p142_141 (word b142 g)]
    rw [h5, h141]

private def p143_142 : View := ⟨[0,1,2,3,4,5],c142⟩
private def p143_143 : View := ⟨[1,2,3,4,5],c143⟩
def b143 : List Nat := [320,324,326,334,771,1283]
def t143 : List View := [p143_142]
private theorem z143_0_64 : Good (check t143 p143_143) 0 64 := fromRun _ _ _ (by decide +kernel)
theorem ok143 (g : Nat → Bool) : score [f142] g ≤ eval f143 g :=
  by
    have h142 := convert b143 f142 p143_142 g (by decide +kernel) (same142 g)
    have h143 := convert b143 f143 p143_143 g (by decide +kernel) (same143 g)
    apply compactUpper b143 _ t143 f143 p143_143 g _ h143 (allRuns _ _ z143_0_64)
    change [eval f142 g] = [get p143_142 (word b143 g)]
    rw [h142]

private def p144_8 : View := ⟨[0],c8⟩
private def p144_143 : View := ⟨[0,1,2,3,4],c143⟩
private def p144_144 : View := ⟨[1,2,3,4],c144⟩
def b144 : List Nat := [324,326,334,771,1283]
def t144 : List View := [p144_8,p144_143]
private theorem z144_0_32 : Good (check t144 p144_144) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok144 (g : Nat → Bool) : score [f008,f143] g ≤ eval f144 g :=
  by
    have h8 := convert b144 f008 p144_8 g (by decide +kernel) (same8 g)
    have h143 := convert b144 f143 p144_143 g (by decide +kernel) (same143 g)
    have h144 := convert b144 f144 p144_144 g (by decide +kernel) (same144 g)
    apply compactUpper b144 _ t144 f144 p144_144 g _ h144 (allRuns _ _ z144_0_32)
    change [eval f008 g,eval f143 g] = [get p144_8 (word b144 g),get p144_143 (word b144 g)]
    rw [h8, h143]

private def p145_9 : View := ⟨[0],c9⟩
private def p145_144 : View := ⟨[0,1,2,3],c144⟩
private def p145_145 : View := ⟨[1,2,3],c145⟩
def b145 : List Nat := [326,334,771,1283]
def t145 : List View := [p145_9,p145_144]
private theorem z145_0_16 : Good (check t145 p145_145) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok145 (g : Nat → Bool) : score [f009,f144] g ≤ eval f145 g :=
  by
    have h9 := convert b145 f009 p145_9 g (by decide +kernel) (same9 g)
    have h144 := convert b145 f144 p145_144 g (by decide +kernel) (same144 g)
    have h145 := convert b145 f145 p145_145 g (by decide +kernel) (same145 g)
    apply compactUpper b145 _ t145 f145 p145_145 g _ h145 (allRuns _ _ z145_0_16)
    change [eval f009 g,eval f144 g] = [get p145_9 (word b145 g),get p145_144 (word b145 g)]
    rw [h9, h144]

private def p146_10 : View := ⟨[0],c10⟩
private def p146_145 : View := ⟨[0,1,2],c145⟩
private def p146_146 : View := ⟨[1,2],c146⟩
def b146 : List Nat := [334,771,1283]
def t146 : List View := [p146_10,p146_145]
private theorem z146_0_8 : Good (check t146 p146_146) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok146 (g : Nat → Bool) : score [f010,f145] g ≤ eval f146 g :=
  by
    have h10 := convert b146 f010 p146_10 g (by decide +kernel) (same10 g)
    have h145 := convert b146 f145 p146_145 g (by decide +kernel) (same145 g)
    have h146 := convert b146 f146 p146_146 g (by decide +kernel) (same146 g)
    apply compactUpper b146 _ t146 f146 p146_146 g _ h146 (allRuns _ _ z146_0_8)
    change [eval f010 g,eval f145 g] = [get p146_10 (word b146 g),get p146_145 (word b146 g)]
    rw [h10, h145]

end Spin491
