import L81SpinTables

namespace Spin491
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p123_92 : View := ⟨[1,0,3],c92⟩
private def p123_95 : View := ⟨[2,0,4],c95⟩
private def p123_123 : View := ⟨[1,2,3,4],c123⟩
def b123 : List Nat := [77,13,69,267,320]
def t123 : List View := [p123_92,p123_95]
private theorem z123_0_32 : Good (check t123 p123_123) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok123 (g : Nat → Bool) : score [f092,f095] g ≤ eval f123 g :=
  by
    have h92 := convert b123 f092 p123_92 g (by decide +kernel) (same92 g)
    have h95 := convert b123 f095 p123_95 g (by decide +kernel) (same95 g)
    have h123 := convert b123 f123 p123_123 g (by decide +kernel) (same123 g)
    apply compactUpper b123 _ t123 f123 p123_123 g _ h123 (allRuns _ _ z123_0_32)
    change [eval f092 g,eval f095 g] = [get p123_92 (word b123 g),get p123_95 (word b123 g)]
    rw [h92, h95]

private def p124_109 : View := ⟨[1,2,0],c109⟩
private def p124_110 : View := ⟨[3,0,4],c110⟩
private def p124_124 : View := ⟨[1,2,3,4],c124⟩
def b124 : List Nat := [270,256,262,267,334]
def t124 : List View := [p124_109,p124_110]
private theorem z124_0_32 : Good (check t124 p124_124) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok124 (g : Nat → Bool) : score [f109,f110] g ≤ eval f124 g :=
  by
    have h109 := convert b124 f109 p124_109 g (by decide +kernel) (same109 g)
    have h110 := convert b124 f110 p124_110 g (by decide +kernel) (same110 g)
    have h124 := convert b124 f124 p124_124 g (by decide +kernel) (same124 g)
    apply compactUpper b124 _ t124 f124 p124_124 g _ h124 (allRuns _ _ z124_0_32)
    change [eval f109 g,eval f110 g] = [get p124_109 (word b124 g),get p124_110 (word b124 g)]
    rw [h109, h110]

private def p125_3 : View := ⟨[0],c3⟩
private def p125_87 : View := ⟨[1,0],c87⟩
private def p125_103 : View := ⟨[2,0,5],c103⟩
private def p125_105 : View := ⟨[0,3],c105⟩
private def p125_107 : View := ⟨[0,4],c107⟩
private def p125_125 : View := ⟨[1,2,3,4,5],c125⟩
def b125 : List Nat := [260,5,259,262,263,324]
def t125 : List View := [p125_3,p125_87,p125_103,p125_105,p125_107]
private theorem z125_0_64 : Good (check t125 p125_125) 0 64 := fromRun _ _ _ (by decide +kernel)
theorem ok125 (g : Nat → Bool) : score [f003,f087,f103,f105,f107] g ≤ eval f125 g :=
  by
    have h3 := convert b125 f003 p125_3 g (by decide +kernel) (same3 g)
    have h87 := convert b125 f087 p125_87 g (by decide +kernel) (same87 g)
    have h103 := convert b125 f103 p125_103 g (by decide +kernel) (same103 g)
    have h105 := convert b125 f105 p125_105 g (by decide +kernel) (same105 g)
    have h107 := convert b125 f107 p125_107 g (by decide +kernel) (same107 g)
    have h125 := convert b125 f125 p125_125 g (by decide +kernel) (same125 g)
    apply compactUpper b125 _ t125 f125 p125_125 g _ h125 (allRuns _ _ z125_0_64)
    change [eval f003 g,eval f087 g,eval f103 g,eval f105 g,eval f107 g] = [get p125_3 (word b125 g),get p125_87 (word b125 g),get p125_103 (word b125 g),get p125_105 (word b125 g),get p125_107 (word b125 g)]
    rw [h3, h87, h103, h105, h107]

private def p126_82 : View := ⟨[0,3,4,5],c82⟩
private def p126_98 : View := ⟨[1,2,0],c98⟩
private def p126_126 : View := ⟨[1,2,3,4,5],c126⟩
def b126 : List Nat := [581,69,326,771,832,836]
def t126 : List View := [p126_82,p126_98]
private theorem z126_0_64 : Good (check t126 p126_126) 0 64 := fromRun _ _ _ (by decide +kernel)
theorem ok126 (g : Nat → Bool) : score [f082,f098] g ≤ eval f126 g :=
  by
    have h82 := convert b126 f082 p126_82 g (by decide +kernel) (same82 g)
    have h98 := convert b126 f098 p126_98 g (by decide +kernel) (same98 g)
    have h126 := convert b126 f126 p126_126 g (by decide +kernel) (same126 g)
    apply compactUpper b126 _ t126 f126 p126_126 g _ h126 (allRuns _ _ z126_0_64)
    change [eval f082 g,eval f098 g] = [get p126_82 (word b126 g),get p126_98 (word b126 g)]
    rw [h82, h98]

private def p127_108 : View := ⟨[2,3,0],c108⟩
private def p127_126 : View := ⟨[1,3,4,5,0],c126⟩
private def p127_127 : View := ⟨[1,2,3,4,5],c127⟩
def b127 : List Nat := [836,69,324,326,771,832]
def t127 : List View := [p127_108,p127_126]
private theorem z127_0_64 : Good (check t127 p127_127) 0 64 := fromRun _ _ _ (by decide +kernel)
theorem ok127 (g : Nat → Bool) : score [f108,f126] g ≤ eval f127 g :=
  by
    have h108 := convert b127 f108 p127_108 g (by decide +kernel) (same108 g)
    have h126 := convert b127 f126 p127_126 g (by decide +kernel) (same126 g)
    have h127 := convert b127 f127 p127_127 g (by decide +kernel) (same127 g)
    apply compactUpper b127 _ t127 f127 p127_127 g _ h127 (allRuns _ _ z127_0_64)
    change [eval f108 g,eval f126 g] = [get p127_108 (word b127 g),get p127_126 (word b127 g)]
    rw [h108, h126]

private def p128_58 : View := ⟨[2,0],c58⟩
private def p128_59 : View := ⟨[2,0],c59⟩
private def p128_60 : View := ⟨[2,4,5,0],c60⟩
private def p128_127 : View := ⟨[1,3,4,6,0],c127⟩
private def p128_128 : View := ⟨[1,2,3,4,5,6],c128⟩
def b128 : List Nat := [832,69,320,324,326,334,771]
def t128 : List View := [p128_58,p128_59,p128_60,p128_127]
private theorem z128_0_128 : Good (check t128 p128_128) 0 128 := fromRun _ _ _ (by decide +kernel)
theorem ok128 (g : Nat → Bool) : score [f058,f059,f060,f127] g ≤ eval f128 g :=
  by
    have h58 := convert b128 f058 p128_58 g (by decide +kernel) (same58 g)
    have h59 := convert b128 f059 p128_59 g (by decide +kernel) (same59 g)
    have h60 := convert b128 f060 p128_60 g (by decide +kernel) (same60 g)
    have h127 := convert b128 f127 p128_127 g (by decide +kernel) (same127 g)
    have h128 := convert b128 f128 p128_128 g (by decide +kernel) (same128 g)
    apply compactUpper b128 _ t128 f128 p128_128 g _ h128 (allRuns _ _ z128_0_128)
    change [eval f058 g,eval f059 g,eval f060 g,eval f127 g] = [get p128_58 (word b128 g),get p128_59 (word b128 g),get p128_60 (word b128 g),get p128_127 (word b128 g)]
    rw [h58, h59, h60, h127]

private def p129_13 : View := ⟨[0],c13⟩
private def p129_68 : View := ⟨[1,2,0,5],c68⟩
private def p129_70 : View := ⟨[3,4,0,6],c70⟩
private def p129_118 : View := ⟨[1,0],c118⟩
private def p129_129 : View := ⟨[1,2,3,4,5,6],c129⟩
def b129 : List Nat := [839,326,327,771,775,1350,1795]
def t129 : List View := [p129_13,p129_68,p129_70,p129_118]
private theorem z129_0_128 : Good (check t129 p129_129) 0 128 := fromRun _ _ _ (by decide +kernel)
theorem ok129 (g : Nat → Bool) : score [f013,f068,f070,f118] g ≤ eval f129 g :=
  by
    have h13 := convert b129 f013 p129_13 g (by decide +kernel) (same13 g)
    have h68 := convert b129 f068 p129_68 g (by decide +kernel) (same68 g)
    have h70 := convert b129 f070 p129_70 g (by decide +kernel) (same70 g)
    have h118 := convert b129 f118 p129_118 g (by decide +kernel) (same118 g)
    have h129 := convert b129 f129 p129_129 g (by decide +kernel) (same129 g)
    apply compactUpper b129 _ t129 f129 p129_129 g _ h129 (allRuns _ _ z129_0_128)
    change [eval f013 g,eval f068 g,eval f070 g,eval f118 g] = [get p129_13 (word b129 g),get p129_68 (word b129 g),get p129_70 (word b129 g),get p129_118 (word b129 g)]
    rw [h13, h68, h70, h118]

private def p130_53 : View := ⟨[3,0],c53⟩
private def p130_54 : View := ⟨[1,2,3,0],c54⟩
private def p130_80 : View := ⟨[4,0,5,6],c80⟩
private def p130_81 : View := ⟨[4,0,5,6],c81⟩
private def p130_130 : View := ⟨[1,2,3,4,5,6],c130⟩
def b130 : List Nat := [1286,262,263,775,1283,1350,1795]
def t130 : List View := [p130_53,p130_54,p130_80,p130_81]
private theorem z130_0_128 : Good (check t130 p130_130) 0 128 := fromRun _ _ _ (by decide +kernel)
theorem ok130 (g : Nat → Bool) : score [f053,f054,f080,f081] g ≤ eval f130 g :=
  by
    have h53 := convert b130 f053 p130_53 g (by decide +kernel) (same53 g)
    have h54 := convert b130 f054 p130_54 g (by decide +kernel) (same54 g)
    have h80 := convert b130 f080 p130_80 g (by decide +kernel) (same80 g)
    have h81 := convert b130 f081 p130_81 g (by decide +kernel) (same81 g)
    have h130 := convert b130 f130 p130_130 g (by decide +kernel) (same130 g)
    apply compactUpper b130 _ t130 f130 p130_130 g _ h130 (allRuns _ _ z130_0_128)
    change [eval f053 g,eval f054 g,eval f080 g,eval f081 g] = [get p130_53 (word b130 g),get p130_54 (word b130 g),get p130_80 (word b130 g),get p130_81 (word b130 g)]
    rw [h53, h54, h80, h81]

end Spin491
