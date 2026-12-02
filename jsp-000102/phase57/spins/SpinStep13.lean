import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p168_166 : View := ⟨[0,1,2,3,4,6,7,8,9,10,11],c166⟩
private def p168_167 : View := ⟨[0,1,2,3,4,5,6,7,9,10,11],c167⟩
private def p168_168 : View := ⟨[1,2,3,4,5,6,7,8,9,10,11],c168⟩
def b168 : List Nat := [3,64,68,71,74,78,96,101,102,1088,1093,1094]
def t168 : List View := [p168_166,p168_167]
private theorem z168_0_128 : Good (check t168 p168_168) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_128_128 : Good (check t168 p168_168) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_256_128 : Good (check t168 p168_168) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_384_128 : Good (check t168 p168_168) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_512_128 : Good (check t168 p168_168) 512 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_640_128 : Good (check t168 p168_168) 640 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_768_128 : Good (check t168 p168_168) 768 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_896_128 : Good (check t168 p168_168) 896 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_1024_128 : Good (check t168 p168_168) 1024 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_1152_128 : Good (check t168 p168_168) 1152 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_1280_128 : Good (check t168 p168_168) 1280 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_1408_128 : Good (check t168 p168_168) 1408 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_1536_128 : Good (check t168 p168_168) 1536 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_1664_128 : Good (check t168 p168_168) 1664 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_1792_128 : Good (check t168 p168_168) 1792 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_1920_128 : Good (check t168 p168_168) 1920 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_2048_128 : Good (check t168 p168_168) 2048 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_2176_128 : Good (check t168 p168_168) 2176 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_2304_128 : Good (check t168 p168_168) 2304 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_2432_128 : Good (check t168 p168_168) 2432 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_2560_128 : Good (check t168 p168_168) 2560 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_2688_128 : Good (check t168 p168_168) 2688 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_2816_128 : Good (check t168 p168_168) 2816 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_2944_128 : Good (check t168 p168_168) 2944 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_3072_128 : Good (check t168 p168_168) 3072 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_3200_128 : Good (check t168 p168_168) 3200 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_3328_128 : Good (check t168 p168_168) 3328 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_3456_128 : Good (check t168 p168_168) 3456 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_3584_128 : Good (check t168 p168_168) 3584 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_3712_128 : Good (check t168 p168_168) 3712 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_3840_128 : Good (check t168 p168_168) 3840 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_3968_128 : Good (check t168 p168_168) 3968 128 := fromRun _ _ _ (by decide +kernel)
private theorem z168_0_256 : Good (check t168 p168_168) 0 256 := joinRuns _ 0 128 128 z168_0_128 z168_128_128
private theorem z168_256_256 : Good (check t168 p168_168) 256 256 := joinRuns _ 256 128 128 z168_256_128 z168_384_128
private theorem z168_512_256 : Good (check t168 p168_168) 512 256 := joinRuns _ 512 128 128 z168_512_128 z168_640_128
private theorem z168_768_256 : Good (check t168 p168_168) 768 256 := joinRuns _ 768 128 128 z168_768_128 z168_896_128
private theorem z168_1024_256 : Good (check t168 p168_168) 1024 256 := joinRuns _ 1024 128 128 z168_1024_128 z168_1152_128
private theorem z168_1280_256 : Good (check t168 p168_168) 1280 256 := joinRuns _ 1280 128 128 z168_1280_128 z168_1408_128
private theorem z168_1536_256 : Good (check t168 p168_168) 1536 256 := joinRuns _ 1536 128 128 z168_1536_128 z168_1664_128
private theorem z168_1792_256 : Good (check t168 p168_168) 1792 256 := joinRuns _ 1792 128 128 z168_1792_128 z168_1920_128
private theorem z168_2048_256 : Good (check t168 p168_168) 2048 256 := joinRuns _ 2048 128 128 z168_2048_128 z168_2176_128
private theorem z168_2304_256 : Good (check t168 p168_168) 2304 256 := joinRuns _ 2304 128 128 z168_2304_128 z168_2432_128
private theorem z168_2560_256 : Good (check t168 p168_168) 2560 256 := joinRuns _ 2560 128 128 z168_2560_128 z168_2688_128
private theorem z168_2816_256 : Good (check t168 p168_168) 2816 256 := joinRuns _ 2816 128 128 z168_2816_128 z168_2944_128
private theorem z168_3072_256 : Good (check t168 p168_168) 3072 256 := joinRuns _ 3072 128 128 z168_3072_128 z168_3200_128
private theorem z168_3328_256 : Good (check t168 p168_168) 3328 256 := joinRuns _ 3328 128 128 z168_3328_128 z168_3456_128
private theorem z168_3584_256 : Good (check t168 p168_168) 3584 256 := joinRuns _ 3584 128 128 z168_3584_128 z168_3712_128
private theorem z168_3840_256 : Good (check t168 p168_168) 3840 256 := joinRuns _ 3840 128 128 z168_3840_128 z168_3968_128
private theorem z168_0_512 : Good (check t168 p168_168) 0 512 := joinRuns _ 0 256 256 z168_0_256 z168_256_256
private theorem z168_512_512 : Good (check t168 p168_168) 512 512 := joinRuns _ 512 256 256 z168_512_256 z168_768_256
private theorem z168_1024_512 : Good (check t168 p168_168) 1024 512 := joinRuns _ 1024 256 256 z168_1024_256 z168_1280_256
private theorem z168_1536_512 : Good (check t168 p168_168) 1536 512 := joinRuns _ 1536 256 256 z168_1536_256 z168_1792_256
private theorem z168_2048_512 : Good (check t168 p168_168) 2048 512 := joinRuns _ 2048 256 256 z168_2048_256 z168_2304_256
private theorem z168_2560_512 : Good (check t168 p168_168) 2560 512 := joinRuns _ 2560 256 256 z168_2560_256 z168_2816_256
private theorem z168_3072_512 : Good (check t168 p168_168) 3072 512 := joinRuns _ 3072 256 256 z168_3072_256 z168_3328_256
private theorem z168_3584_512 : Good (check t168 p168_168) 3584 512 := joinRuns _ 3584 256 256 z168_3584_256 z168_3840_256
private theorem z168_0_1024 : Good (check t168 p168_168) 0 1024 := joinRuns _ 0 512 512 z168_0_512 z168_512_512
private theorem z168_1024_1024 : Good (check t168 p168_168) 1024 1024 := joinRuns _ 1024 512 512 z168_1024_512 z168_1536_512
private theorem z168_2048_1024 : Good (check t168 p168_168) 2048 1024 := joinRuns _ 2048 512 512 z168_2048_512 z168_2560_512
private theorem z168_3072_1024 : Good (check t168 p168_168) 3072 1024 := joinRuns _ 3072 512 512 z168_3072_512 z168_3584_512
private theorem z168_0_2048 : Good (check t168 p168_168) 0 2048 := joinRuns _ 0 1024 1024 z168_0_1024 z168_1024_1024
private theorem z168_2048_2048 : Good (check t168 p168_168) 2048 2048 := joinRuns _ 2048 1024 1024 z168_2048_1024 z168_3072_1024
private theorem z168_0_4096 : Good (check t168 p168_168) 0 4096 := joinRuns _ 0 2048 2048 z168_0_2048 z168_2048_2048
theorem ok168 (g : Nat → Bool) : score [f166,f167] g ≤ eval f168 g :=
  by
    have h166 := convert b168 f166 p168_166 g (by decide +kernel) (same166 g)
    have h167 := convert b168 f167 p168_167 g (by decide +kernel) (same167 g)
    have h168 := convert b168 f168 p168_168 g (by decide +kernel) (same168 g)
    apply compactUpper b168 _ t168 f168 p168_168 g _ h168 (allRuns _ _ z168_0_4096)
    change [eval f166 g,eval f167 g] = [get p168_166 (word b168 g),get p168_167 (word b168 g)]
    rw [h166, h167]

end Spin401
