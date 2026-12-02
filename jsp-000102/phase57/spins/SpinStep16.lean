import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p171_6 : View := ⟨[0],c6⟩
private def p171_170 : View := ⟨[0,1,2,3,4,5,6,7,8],c170⟩
private def p171_171 : View := ⟨[1,2,3,4,5,6,7,8],c171⟩
def b171 : List Nat := [71,74,78,96,101,102,1088,1093,1094]
def t171 : List View := [p171_6,p171_170]
private theorem z171_0_128 : Good (check t171 p171_171) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z171_128_128 : Good (check t171 p171_171) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z171_256_128 : Good (check t171 p171_171) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z171_384_128 : Good (check t171 p171_171) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z171_0_256 : Good (check t171 p171_171) 0 256 := joinRuns _ 0 128 128 z171_0_128 z171_128_128
private theorem z171_256_256 : Good (check t171 p171_171) 256 256 := joinRuns _ 256 128 128 z171_256_128 z171_384_128
private theorem z171_0_512 : Good (check t171 p171_171) 0 512 := joinRuns _ 0 256 256 z171_0_256 z171_256_256
theorem ok171 (g : Nat → Bool) : score [f006,f170] g ≤ eval f171 g :=
  by
    have h6 := convert b171 f006 p171_6 g (by decide +kernel) (same6 g)
    have h170 := convert b171 f170 p171_170 g (by decide +kernel) (same170 g)
    have h171 := convert b171 f171 p171_171 g (by decide +kernel) (same171 g)
    apply compactUpper b171 _ t171 f171 p171_171 g _ h171 (allRuns _ _ z171_0_512)
    change [eval f006 g,eval f170 g] = [get p171_6 (word b171 g),get p171_170 (word b171 g)]
    rw [h6, h170]

end Spin401
