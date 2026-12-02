import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p170_5 : View := ⟨[0],c5⟩
private def p170_169 : View := ⟨[0,1,2,3,4,5,6,7,8,9],c169⟩
private def p170_170 : View := ⟨[1,2,3,4,5,6,7,8,9],c170⟩
def b170 : List Nat := [68,71,74,78,96,101,102,1088,1093,1094]
def t170 : List View := [p170_5,p170_169]
private theorem z170_0_128 : Good (check t170 p170_170) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z170_128_128 : Good (check t170 p170_170) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z170_256_128 : Good (check t170 p170_170) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z170_384_128 : Good (check t170 p170_170) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z170_512_128 : Good (check t170 p170_170) 512 128 := fromRun _ _ _ (by decide +kernel)
private theorem z170_640_128 : Good (check t170 p170_170) 640 128 := fromRun _ _ _ (by decide +kernel)
private theorem z170_768_128 : Good (check t170 p170_170) 768 128 := fromRun _ _ _ (by decide +kernel)
private theorem z170_896_128 : Good (check t170 p170_170) 896 128 := fromRun _ _ _ (by decide +kernel)
private theorem z170_0_256 : Good (check t170 p170_170) 0 256 := joinRuns _ 0 128 128 z170_0_128 z170_128_128
private theorem z170_256_256 : Good (check t170 p170_170) 256 256 := joinRuns _ 256 128 128 z170_256_128 z170_384_128
private theorem z170_512_256 : Good (check t170 p170_170) 512 256 := joinRuns _ 512 128 128 z170_512_128 z170_640_128
private theorem z170_768_256 : Good (check t170 p170_170) 768 256 := joinRuns _ 768 128 128 z170_768_128 z170_896_128
private theorem z170_0_512 : Good (check t170 p170_170) 0 512 := joinRuns _ 0 256 256 z170_0_256 z170_256_256
private theorem z170_512_512 : Good (check t170 p170_170) 512 512 := joinRuns _ 512 256 256 z170_512_256 z170_768_256
private theorem z170_0_1024 : Good (check t170 p170_170) 0 1024 := joinRuns _ 0 512 512 z170_0_512 z170_512_512
theorem ok170 (g : Nat → Bool) : score [f005,f169] g ≤ eval f170 g :=
  by
    have h5 := convert b170 f005 p170_5 g (by decide +kernel) (same5 g)
    have h169 := convert b170 f169 p170_169 g (by decide +kernel) (same169 g)
    have h170 := convert b170 f170 p170_170 g (by decide +kernel) (same170 g)
    apply compactUpper b170 _ t170 f170 p170_170 g _ h170 (allRuns _ _ z170_0_1024)
    change [eval f005 g,eval f169 g] = [get p170_5 (word b170 g),get p170_169 (word b170 g)]
    rw [h5, h169]

end Spin401
