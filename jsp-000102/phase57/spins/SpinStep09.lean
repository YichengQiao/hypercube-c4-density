import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p164_163 : View := ⟨[1,2,3,4,5,0,6,7,8],c163⟩
private def p164_164 : View := ⟨[1,2,3,4,5,6,7,8],c164⟩
def b164 : List Nat := [97,3,66,68,71,96,101,102,1088]
def t164 : List View := [p164_163]
private theorem z164_0_128 : Good (check t164 p164_164) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z164_128_128 : Good (check t164 p164_164) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z164_256_128 : Good (check t164 p164_164) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z164_384_128 : Good (check t164 p164_164) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z164_0_256 : Good (check t164 p164_164) 0 256 := joinRuns _ 0 128 128 z164_0_128 z164_128_128
private theorem z164_256_256 : Good (check t164 p164_164) 256 256 := joinRuns _ 256 128 128 z164_256_128 z164_384_128
private theorem z164_0_512 : Good (check t164 p164_164) 0 512 := joinRuns _ 0 256 256 z164_0_256 z164_256_256
theorem ok164 (g : Nat → Bool) : score [f163] g ≤ eval f164 g :=
  by
    have h163 := convert b164 f163 p164_163 g (by decide +kernel) (same163 g)
    have h164 := convert b164 f164 p164_164 g (by decide +kernel) (same164 g)
    apply compactUpper b164 _ t164 f164 p164_164 g _ h164 (allRuns _ _ z164_0_512)
    change [eval f163 g] = [get p164_163 (word b164 g)]
    rw [h163]

end Spin401
