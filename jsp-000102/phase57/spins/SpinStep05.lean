import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p139_138 : View := ⟨[1,2,0],c138⟩
private def p139_139 : View := ⟨[1,2],c139⟩
def b139 : List Nat := [1605,1093,1094]
def t139 : List View := [p139_138]
private theorem z139_0_8 : Good (check t139 p139_139) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok139 (g : Nat → Bool) : score [f138] g ≤ eval f139 g :=
  by
    have h138 := convert b139 f138 p139_138 g (by decide +kernel) (same138 g)
    have h139 := convert b139 f139 p139_139 g (by decide +kernel) (same139 g)
    apply compactUpper b139 _ t139 f139 p139_139 g _ h139 (allRuns _ _ z139_0_8)
    change [eval f138 g] = [get p139_138 (word b139 g)]
    rw [h138]

private def p140_91 : View := ⟨[1,3,0],c91⟩
private def p140_92 : View := ⟨[1,2,3,0],c92⟩
private def p140_140 : View := ⟨[1,2,3],c140⟩
def b140 : List Nat := [1600,1088,1094,1102]
def t140 : List View := [p140_91,p140_92]
private theorem z140_0_16 : Good (check t140 p140_140) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok140 (g : Nat → Bool) : score [f091,f092] g ≤ eval f140 g :=
  by
    have h91 := convert b140 f091 p140_91 g (by decide +kernel) (same91 g)
    have h92 := convert b140 f092 p140_92 g (by decide +kernel) (same92 g)
    have h140 := convert b140 f140 p140_140 g (by decide +kernel) (same140 g)
    apply compactUpper b140 _ t140 f140 p140_140 g _ h140 (allRuns _ _ z140_0_16)
    change [eval f091 g,eval f092 g] = [get p140_91 (word b140 g),get p140_92 (word b140 g)]
    rw [h91, h92]

private def p141_96 : View := ⟨[1,2,0,3,4],c96⟩
private def p141_141 : View := ⟨[1,2,3,4],c141⟩
def b141 : List Nat := [73,11,64,77,78]
def t141 : List View := [p141_96]
private theorem z141_0_32 : Good (check t141 p141_141) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok141 (g : Nat → Bool) : score [f096] g ≤ eval f141 g :=
  by
    have h96 := convert b141 f096 p141_96 g (by decide +kernel) (same96 g)
    have h141 := convert b141 f141 p141_141 g (by decide +kernel) (same141 g)
    apply compactUpper b141 _ t141 f141 p141_141 g _ h141 (allRuns _ _ z141_0_32)
    change [eval f096 g] = [get p141_96 (word b141 g)]
    rw [h96]

private def p142_24 : View := ⟨[1,0],c24⟩
private def p142_25 : View := ⟨[1,0,2,4],c25⟩
private def p142_100 : View := ⟨[0,3],c100⟩
private def p142_142 : View := ⟨[1,2,3,4],c142⟩
def b142 : List Nat := [7,3,71,1024,1027]
def t142 : List View := [p142_24,p142_25,p142_100]
private theorem z142_0_32 : Good (check t142 p142_142) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok142 (g : Nat → Bool) : score [f024,f025,f100] g ≤ eval f142 g :=
  by
    have h24 := convert b142 f024 p142_24 g (by decide +kernel) (same24 g)
    have h25 := convert b142 f025 p142_25 g (by decide +kernel) (same25 g)
    have h100 := convert b142 f100 p142_100 g (by decide +kernel) (same100 g)
    have h142 := convert b142 f142 p142_142 g (by decide +kernel) (same142 g)
    apply compactUpper b142 _ t142 f142 p142_142 g _ h142 (allRuns _ _ z142_0_32)
    change [eval f024 g,eval f025 g,eval f100 g] = [get p142_24 (word b142 g),get p142_25 (word b142 g),get p142_100 (word b142 g)]
    rw [h24, h25, h100]

private def p143_8 : View := ⟨[0],c8⟩
private def p143_113 : View := ⟨[3,0],c113⟩
private def p143_116 : View := ⟨[1,2,0],c116⟩
private def p143_120 : View := ⟨[0,4],c120⟩
private def p143_143 : View := ⟨[1,2,3,4],c143⟩
def b143 : List Nat := [76,64,68,74,79]
def t143 : List View := [p143_8,p143_113,p143_116,p143_120]
private theorem z143_0_32 : Good (check t143 p143_143) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok143 (g : Nat → Bool) : score [f008,f113,f116,f120] g ≤ eval f143 g :=
  by
    have h8 := convert b143 f008 p143_8 g (by decide +kernel) (same8 g)
    have h113 := convert b143 f113 p143_113 g (by decide +kernel) (same113 g)
    have h116 := convert b143 f116 p143_116 g (by decide +kernel) (same116 g)
    have h120 := convert b143 f120 p143_120 g (by decide +kernel) (same120 g)
    have h143 := convert b143 f143 p143_143 g (by decide +kernel) (same143 g)
    apply compactUpper b143 _ t143 f143 p143_143 g _ h143 (allRuns _ _ z143_0_32)
    change [eval f008 g,eval f113 g,eval f116 g,eval f120 g] = [get p143_8 (word b143 g),get p143_113 (word b143 g),get p143_116 (word b143 g),get p143_120 (word b143 g)]
    rw [h8, h113, h116, h120]

private def p144_0 : View := ⟨[0],c0⟩
private def p144_101 : View := ⟨[0,1,3],c101⟩
private def p144_102 : View := ⟨[0,2,4],c102⟩
private def p144_144 : View := ⟨[1,2,3,4],c144⟩
def b144 : List Nat := [1,2,3,33,65]
def t144 : List View := [p144_0,p144_101,p144_102]
private theorem z144_0_32 : Good (check t144 p144_144) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok144 (g : Nat → Bool) : score [f000,f101,f102] g ≤ eval f144 g :=
  by
    have h0 := convert b144 f000 p144_0 g (by decide +kernel) (same0 g)
    have h101 := convert b144 f101 p144_101 g (by decide +kernel) (same101 g)
    have h102 := convert b144 f102 p144_102 g (by decide +kernel) (same102 g)
    have h144 := convert b144 f144 p144_144 g (by decide +kernel) (same144 g)
    apply compactUpper b144 _ t144 f144 p144_144 g _ h144 (allRuns _ _ z144_0_32)
    change [eval f000 g,eval f101 g,eval f102 g] = [get p144_0 (word b144 g),get p144_101 (word b144 g),get p144_102 (word b144 g)]
    rw [h0, h101, h102]

private def p145_22 : View := ⟨[0,1],c22⟩
private def p145_23 : View := ⟨[0,1,3,5],c23⟩
private def p145_144 : View := ⟨[0,1,2,4],c144⟩
private def p145_145 : View := ⟨[1,2,3,4,5],c145⟩
def b145 : List Nat := [2,3,33,35,65,66]
def t145 : List View := [p145_22,p145_23,p145_144]
private theorem z145_0_64 : Good (check t145 p145_145) 0 64 := fromRun _ _ _ (by decide +kernel)
theorem ok145 (g : Nat → Bool) : score [f022,f023,f144] g ≤ eval f145 g :=
  by
    have h22 := convert b145 f022 p145_22 g (by decide +kernel) (same22 g)
    have h23 := convert b145 f023 p145_23 g (by decide +kernel) (same23 g)
    have h144 := convert b145 f144 p145_144 g (by decide +kernel) (same144 g)
    have h145 := convert b145 f145 p145_145 g (by decide +kernel) (same145 g)
    apply compactUpper b145 _ t145 f145 p145_145 g _ h145 (allRuns _ _ z145_0_64)
    change [eval f022 g,eval f023 g,eval f144 g] = [get p145_22 (word b145 g),get p145_23 (word b145 g),get p145_144 (word b145 g)]
    rw [h22, h23, h144]

private def p146_107 : View := ⟨[0,2,5],c107⟩
private def p146_145 : View := ⟨[1,0,2,3,4],c145⟩
private def p146_146 : View := ⟨[1,2,3,4,5],c146⟩
def b146 : List Nat := [33,3,35,65,66,97]
def t146 : List View := [p146_107,p146_145]
private theorem z146_0_64 : Good (check t146 p146_146) 0 64 := fromRun _ _ _ (by decide +kernel)
theorem ok146 (g : Nat → Bool) : score [f107,f145] g ≤ eval f146 g :=
  by
    have h107 := convert b146 f107 p146_107 g (by decide +kernel) (same107 g)
    have h145 := convert b146 f145 p146_145 g (by decide +kernel) (same145 g)
    have h146 := convert b146 f146 p146_146 g (by decide +kernel) (same146 g)
    apply compactUpper b146 _ t146 f146 p146_146 g _ h146 (allRuns _ _ z146_0_64)
    change [eval f107 g,eval f145 g] = [get p146_107 (word b146 g),get p146_145 (word b146 g)]
    rw [h107, h145]

end Spin401
