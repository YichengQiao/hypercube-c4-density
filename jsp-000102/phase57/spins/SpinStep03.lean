import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p123_64 : View := ⟨[2,3,0],c64⟩
private def p123_65 : View := ⟨[1,2,3,0],c65⟩
private def p123_123 : View := ⟨[1,2,3],c123⟩
def b123 : List Nat := [330,74,77,109]
def t123 : List View := [p123_64,p123_65]
private theorem z123_0_16 : Good (check t123 p123_123) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok123 (g : Nat → Bool) : score [f064,f065] g ≤ eval f123 g :=
  by
    have h64 := convert b123 f064 p123_64 g (by decide +kernel) (same64 g)
    have h65 := convert b123 f065 p123_65 g (by decide +kernel) (same65 g)
    have h123 := convert b123 f123 p123_123 g (by decide +kernel) (same123 g)
    apply compactUpper b123 _ t123 f123 p123_123 g _ h123 (allRuns _ _ z123_0_16)
    change [eval f064 g,eval f065 g] = [get p123_64 (word b123 g),get p123_65 (word b123 g)]
    rw [h64, h65]

private def p124_72 : View := ⟨[1,0,3],c72⟩
private def p124_73 : View := ⟨[1,2,0,3],c73⟩
private def p124_124 : View := ⟨[1,2,3],c124⟩
def b124 : List Nat := [335,77,79,1101]
def t124 : List View := [p124_72,p124_73]
private theorem z124_0_16 : Good (check t124 p124_124) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok124 (g : Nat → Bool) : score [f072,f073] g ≤ eval f124 g :=
  by
    have h72 := convert b124 f072 p124_72 g (by decide +kernel) (same72 g)
    have h73 := convert b124 f073 p124_73 g (by decide +kernel) (same73 g)
    have h124 := convert b124 f124 p124_124 g (by decide +kernel) (same124 g)
    apply compactUpper b124 _ t124 f124 p124_124 g _ h124 (allRuns _ _ z124_0_16)
    change [eval f072 g,eval f073 g] = [get p124_72 (word b124 g),get p124_73 (word b124 g)]
    rw [h72, h73]

private def p125_76 : View := ⟨[1,3,0],c76⟩
private def p125_77 : View := ⟨[1,2,3,0],c77⟩
private def p125_125 : View := ⟨[1,2,3],c125⟩
def b125 : List Nat := [352,96,101,109]
def t125 : List View := [p125_76,p125_77]
private theorem z125_0_16 : Good (check t125 p125_125) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok125 (g : Nat → Bool) : score [f076,f077] g ≤ eval f125 g :=
  by
    have h76 := convert b125 f076 p125_76 g (by decide +kernel) (same76 g)
    have h77 := convert b125 f077 p125_77 g (by decide +kernel) (same77 g)
    have h125 := convert b125 f125 p125_125 g (by decide +kernel) (same125 g)
    apply compactUpper b125 _ t125 f125 p125_125 g _ h125 (allRuns _ _ z125_0_16)
    change [eval f076 g,eval f077 g] = [get p125_76 (word b125 g),get p125_77 (word b125 g)]
    rw [h76, h77]

private def p126_80 : View := ⟨[0,3],c80⟩
private def p126_81 : View := ⟨[1,2,0,3],c81⟩
private def p126_126 : View := ⟨[1,2,3],c126⟩
def b126 : List Nat := [358,101,102,613]
def t126 : List View := [p126_80,p126_81]
private theorem z126_0_16 : Good (check t126 p126_126) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok126 (g : Nat → Bool) : score [f080,f081] g ≤ eval f126 g :=
  by
    have h80 := convert b126 f080 p126_80 g (by decide +kernel) (same80 g)
    have h81 := convert b126 f081 p126_81 g (by decide +kernel) (same81 g)
    have h126 := convert b126 f126 p126_126 g (by decide +kernel) (same126 g)
    apply compactUpper b126 _ t126 f126 p126_126 g _ h126 (allRuns _ _ z126_0_16)
    change [eval f080 g,eval f081 g] = [get p126_80 (word b126 g),get p126_81 (word b126 g)]
    rw [h80, h81]

private def p127_126 : View := ⟨[1,2,0],c126⟩
private def p127_127 : View := ⟨[1,2],c127⟩
def b127 : List Nat := [613,101,102]
def t127 : List View := [p127_126]
private theorem z127_0_8 : Good (check t127 p127_127) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok127 (g : Nat → Bool) : score [f126] g ≤ eval f127 g :=
  by
    have h126 := convert b127 f126 p127_126 g (by decide +kernel) (same126 g)
    have h127 := convert b127 f127 p127_127 g (by decide +kernel) (same127 g)
    apply compactUpper b127 _ t127 f127 p127_127 g _ h127 (allRuns _ _ z127_0_8)
    change [eval f126 g] = [get p127_126 (word b127 g)]
    rw [h126]

private def p128_52 : View := ⟨[2,0],c52⟩
private def p128_53 : View := ⟨[1,2,3,0],c53⟩
private def p128_128 : View := ⟨[1,2,3],c128⟩
def b128 : List Nat := [578,66,70,102]
def t128 : List View := [p128_52,p128_53]
private theorem z128_0_16 : Good (check t128 p128_128) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok128 (g : Nat → Bool) : score [f052,f053] g ≤ eval f128 g :=
  by
    have h52 := convert b128 f052 p128_52 g (by decide +kernel) (same52 g)
    have h53 := convert b128 f053 p128_53 g (by decide +kernel) (same53 g)
    have h128 := convert b128 f128 p128_128 g (by decide +kernel) (same128 g)
    apply compactUpper b128 _ t128 f128 p128_128 g _ h128 (allRuns _ _ z128_0_16)
    change [eval f052 g,eval f053 g] = [get p128_52 (word b128 g),get p128_53 (word b128 g)]
    rw [h52, h53]

private def p129_60 : View := ⟨[1,0],c60⟩
private def p129_61 : View := ⟨[1,2,0,3],c61⟩
private def p129_129 : View := ⟨[1,2,3],c129⟩
def b129 : List Nat := [583,70,71,1094]
def t129 : List View := [p129_60,p129_61]
private theorem z129_0_16 : Good (check t129 p129_129) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok129 (g : Nat → Bool) : score [f060,f061] g ≤ eval f129 g :=
  by
    have h60 := convert b129 f060 p129_60 g (by decide +kernel) (same60 g)
    have h61 := convert b129 f061 p129_61 g (by decide +kernel) (same61 g)
    have h129 := convert b129 f129 p129_129 g (by decide +kernel) (same129 g)
    apply compactUpper b129 _ t129 f129 p129_129 g _ h129 (allRuns _ _ z129_0_16)
    change [eval f060 g,eval f061 g] = [get p129_60 (word b129 g),get p129_61 (word b129 g)]
    rw [h60, h61]

private def p130_66 : View := ⟨[2,3,0],c66⟩
private def p130_67 : View := ⟨[1,2,3,0],c67⟩
private def p130_130 : View := ⟨[1,2,3],c130⟩
def b130 : List Nat := [586,74,78,110]
def t130 : List View := [p130_66,p130_67]
private theorem z130_0_16 : Good (check t130 p130_130) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok130 (g : Nat → Bool) : score [f066,f067] g ≤ eval f130 g :=
  by
    have h66 := convert b130 f066 p130_66 g (by decide +kernel) (same66 g)
    have h67 := convert b130 f067 p130_67 g (by decide +kernel) (same67 g)
    have h130 := convert b130 f130 p130_130 g (by decide +kernel) (same130 g)
    apply compactUpper b130 _ t130 f130 p130_130 g _ h130 (allRuns _ _ z130_0_16)
    change [eval f066 g,eval f067 g] = [get p130_66 (word b130 g),get p130_67 (word b130 g)]
    rw [h66, h67]

end Spin401
