import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p169_34 : View := ⟨[0,5],c34⟩
private def p169_35 : View := ⟨[0,5],c35⟩
private def p169_39 : View := ⟨[0,8],c39⟩
private def p169_40 : View := ⟨[0,8],c40⟩
private def p169_168 : View := ⟨[0,1,2,3,4,5,6,7,8,9,10],c168⟩
private def p169_169 : View := ⟨[1,2,3,4,5,6,7,8,9,10],c169⟩
def b169 : List Nat := [64,68,71,74,78,96,101,102,1088,1093,1094]
def t169 : List View := [p169_34,p169_35,p169_39,p169_40,p169_168]
private theorem z169_0_128 : Good (check t169 p169_169) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_128_128 : Good (check t169 p169_169) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_256_128 : Good (check t169 p169_169) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_384_128 : Good (check t169 p169_169) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_512_128 : Good (check t169 p169_169) 512 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_640_128 : Good (check t169 p169_169) 640 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_768_128 : Good (check t169 p169_169) 768 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_896_128 : Good (check t169 p169_169) 896 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_1024_128 : Good (check t169 p169_169) 1024 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_1152_128 : Good (check t169 p169_169) 1152 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_1280_128 : Good (check t169 p169_169) 1280 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_1408_128 : Good (check t169 p169_169) 1408 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_1536_128 : Good (check t169 p169_169) 1536 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_1664_128 : Good (check t169 p169_169) 1664 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_1792_128 : Good (check t169 p169_169) 1792 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_1920_128 : Good (check t169 p169_169) 1920 128 := fromRun _ _ _ (by decide +kernel)
private theorem z169_0_256 : Good (check t169 p169_169) 0 256 := joinRuns _ 0 128 128 z169_0_128 z169_128_128
private theorem z169_256_256 : Good (check t169 p169_169) 256 256 := joinRuns _ 256 128 128 z169_256_128 z169_384_128
private theorem z169_512_256 : Good (check t169 p169_169) 512 256 := joinRuns _ 512 128 128 z169_512_128 z169_640_128
private theorem z169_768_256 : Good (check t169 p169_169) 768 256 := joinRuns _ 768 128 128 z169_768_128 z169_896_128
private theorem z169_1024_256 : Good (check t169 p169_169) 1024 256 := joinRuns _ 1024 128 128 z169_1024_128 z169_1152_128
private theorem z169_1280_256 : Good (check t169 p169_169) 1280 256 := joinRuns _ 1280 128 128 z169_1280_128 z169_1408_128
private theorem z169_1536_256 : Good (check t169 p169_169) 1536 256 := joinRuns _ 1536 128 128 z169_1536_128 z169_1664_128
private theorem z169_1792_256 : Good (check t169 p169_169) 1792 256 := joinRuns _ 1792 128 128 z169_1792_128 z169_1920_128
private theorem z169_0_512 : Good (check t169 p169_169) 0 512 := joinRuns _ 0 256 256 z169_0_256 z169_256_256
private theorem z169_512_512 : Good (check t169 p169_169) 512 512 := joinRuns _ 512 256 256 z169_512_256 z169_768_256
private theorem z169_1024_512 : Good (check t169 p169_169) 1024 512 := joinRuns _ 1024 256 256 z169_1024_256 z169_1280_256
private theorem z169_1536_512 : Good (check t169 p169_169) 1536 512 := joinRuns _ 1536 256 256 z169_1536_256 z169_1792_256
private theorem z169_0_1024 : Good (check t169 p169_169) 0 1024 := joinRuns _ 0 512 512 z169_0_512 z169_512_512
private theorem z169_1024_1024 : Good (check t169 p169_169) 1024 1024 := joinRuns _ 1024 512 512 z169_1024_512 z169_1536_512
private theorem z169_0_2048 : Good (check t169 p169_169) 0 2048 := joinRuns _ 0 1024 1024 z169_0_1024 z169_1024_1024
theorem ok169 (g : Nat → Bool) : score [f034,f035,f039,f040,f168] g ≤ eval f169 g :=
  by
    have h34 := convert b169 f034 p169_34 g (by decide +kernel) (same34 g)
    have h35 := convert b169 f035 p169_35 g (by decide +kernel) (same35 g)
    have h39 := convert b169 f039 p169_39 g (by decide +kernel) (same39 g)
    have h40 := convert b169 f040 p169_40 g (by decide +kernel) (same40 g)
    have h168 := convert b169 f168 p169_168 g (by decide +kernel) (same168 g)
    have h169 := convert b169 f169 p169_169 g (by decide +kernel) (same169 g)
    apply compactUpper b169 _ t169 f169 p169_169 g _ h169 (allRuns _ _ z169_0_2048)
    change [eval f034 g,eval f035 g,eval f039 g,eval f040 g,eval f168 g] = [get p169_34 (word b169 g),get p169_35 (word b169 g),get p169_39 (word b169 g),get p169_40 (word b169 g),get p169_168 (word b169 g)]
    rw [h34, h35, h39, h40, h168]

end Spin401
