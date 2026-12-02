import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p167_148 : View := ⟨[5,0,7,8],c148⟩
private def p167_162 : View := ⟨[1,2,4,0,6,9,10,11],c162⟩
private def p167_165 : View := ⟨[2,3,4,5,0,6,9,10,11],c165⟩
private def p167_167 : View := ⟨[1,2,3,4,5,6,7,8,9,10,11],c167⟩
def b167 : List Nat := [77,3,64,68,71,74,78,96,101,1088,1093,1094]
def t167 : List View := [p167_148,p167_162,p167_165]
private theorem z167_0_128 : Good (check t167 p167_167) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_128_128 : Good (check t167 p167_167) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_256_128 : Good (check t167 p167_167) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_384_128 : Good (check t167 p167_167) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_512_128 : Good (check t167 p167_167) 512 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_640_128 : Good (check t167 p167_167) 640 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_768_128 : Good (check t167 p167_167) 768 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_896_128 : Good (check t167 p167_167) 896 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_1024_128 : Good (check t167 p167_167) 1024 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_1152_128 : Good (check t167 p167_167) 1152 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_1280_128 : Good (check t167 p167_167) 1280 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_1408_128 : Good (check t167 p167_167) 1408 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_1536_128 : Good (check t167 p167_167) 1536 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_1664_128 : Good (check t167 p167_167) 1664 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_1792_128 : Good (check t167 p167_167) 1792 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_1920_128 : Good (check t167 p167_167) 1920 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_2048_128 : Good (check t167 p167_167) 2048 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_2176_128 : Good (check t167 p167_167) 2176 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_2304_128 : Good (check t167 p167_167) 2304 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_2432_128 : Good (check t167 p167_167) 2432 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_2560_128 : Good (check t167 p167_167) 2560 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_2688_128 : Good (check t167 p167_167) 2688 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_2816_128 : Good (check t167 p167_167) 2816 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_2944_128 : Good (check t167 p167_167) 2944 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_3072_128 : Good (check t167 p167_167) 3072 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_3200_128 : Good (check t167 p167_167) 3200 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_3328_128 : Good (check t167 p167_167) 3328 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_3456_128 : Good (check t167 p167_167) 3456 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_3584_128 : Good (check t167 p167_167) 3584 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_3712_128 : Good (check t167 p167_167) 3712 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_3840_128 : Good (check t167 p167_167) 3840 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_3968_128 : Good (check t167 p167_167) 3968 128 := fromRun _ _ _ (by decide +kernel)
private theorem z167_0_256 : Good (check t167 p167_167) 0 256 := joinRuns _ 0 128 128 z167_0_128 z167_128_128
private theorem z167_256_256 : Good (check t167 p167_167) 256 256 := joinRuns _ 256 128 128 z167_256_128 z167_384_128
private theorem z167_512_256 : Good (check t167 p167_167) 512 256 := joinRuns _ 512 128 128 z167_512_128 z167_640_128
private theorem z167_768_256 : Good (check t167 p167_167) 768 256 := joinRuns _ 768 128 128 z167_768_128 z167_896_128
private theorem z167_1024_256 : Good (check t167 p167_167) 1024 256 := joinRuns _ 1024 128 128 z167_1024_128 z167_1152_128
private theorem z167_1280_256 : Good (check t167 p167_167) 1280 256 := joinRuns _ 1280 128 128 z167_1280_128 z167_1408_128
private theorem z167_1536_256 : Good (check t167 p167_167) 1536 256 := joinRuns _ 1536 128 128 z167_1536_128 z167_1664_128
private theorem z167_1792_256 : Good (check t167 p167_167) 1792 256 := joinRuns _ 1792 128 128 z167_1792_128 z167_1920_128
private theorem z167_2048_256 : Good (check t167 p167_167) 2048 256 := joinRuns _ 2048 128 128 z167_2048_128 z167_2176_128
private theorem z167_2304_256 : Good (check t167 p167_167) 2304 256 := joinRuns _ 2304 128 128 z167_2304_128 z167_2432_128
private theorem z167_2560_256 : Good (check t167 p167_167) 2560 256 := joinRuns _ 2560 128 128 z167_2560_128 z167_2688_128
private theorem z167_2816_256 : Good (check t167 p167_167) 2816 256 := joinRuns _ 2816 128 128 z167_2816_128 z167_2944_128
private theorem z167_3072_256 : Good (check t167 p167_167) 3072 256 := joinRuns _ 3072 128 128 z167_3072_128 z167_3200_128
private theorem z167_3328_256 : Good (check t167 p167_167) 3328 256 := joinRuns _ 3328 128 128 z167_3328_128 z167_3456_128
private theorem z167_3584_256 : Good (check t167 p167_167) 3584 256 := joinRuns _ 3584 128 128 z167_3584_128 z167_3712_128
private theorem z167_3840_256 : Good (check t167 p167_167) 3840 256 := joinRuns _ 3840 128 128 z167_3840_128 z167_3968_128
private theorem z167_0_512 : Good (check t167 p167_167) 0 512 := joinRuns _ 0 256 256 z167_0_256 z167_256_256
private theorem z167_512_512 : Good (check t167 p167_167) 512 512 := joinRuns _ 512 256 256 z167_512_256 z167_768_256
private theorem z167_1024_512 : Good (check t167 p167_167) 1024 512 := joinRuns _ 1024 256 256 z167_1024_256 z167_1280_256
private theorem z167_1536_512 : Good (check t167 p167_167) 1536 512 := joinRuns _ 1536 256 256 z167_1536_256 z167_1792_256
private theorem z167_2048_512 : Good (check t167 p167_167) 2048 512 := joinRuns _ 2048 256 256 z167_2048_256 z167_2304_256
private theorem z167_2560_512 : Good (check t167 p167_167) 2560 512 := joinRuns _ 2560 256 256 z167_2560_256 z167_2816_256
private theorem z167_3072_512 : Good (check t167 p167_167) 3072 512 := joinRuns _ 3072 256 256 z167_3072_256 z167_3328_256
private theorem z167_3584_512 : Good (check t167 p167_167) 3584 512 := joinRuns _ 3584 256 256 z167_3584_256 z167_3840_256
private theorem z167_0_1024 : Good (check t167 p167_167) 0 1024 := joinRuns _ 0 512 512 z167_0_512 z167_512_512
private theorem z167_1024_1024 : Good (check t167 p167_167) 1024 1024 := joinRuns _ 1024 512 512 z167_1024_512 z167_1536_512
private theorem z167_2048_1024 : Good (check t167 p167_167) 2048 1024 := joinRuns _ 2048 512 512 z167_2048_512 z167_2560_512
private theorem z167_3072_1024 : Good (check t167 p167_167) 3072 1024 := joinRuns _ 3072 512 512 z167_3072_512 z167_3584_512
private theorem z167_0_2048 : Good (check t167 p167_167) 0 2048 := joinRuns _ 0 1024 1024 z167_0_1024 z167_1024_1024
private theorem z167_2048_2048 : Good (check t167 p167_167) 2048 2048 := joinRuns _ 2048 1024 1024 z167_2048_1024 z167_3072_1024
private theorem z167_0_4096 : Good (check t167 p167_167) 0 4096 := joinRuns _ 0 2048 2048 z167_0_2048 z167_2048_2048
theorem ok167 (g : Nat → Bool) : score [f148,f162,f165] g ≤ eval f167 g :=
  by
    have h148 := convert b167 f148 p167_148 g (by decide +kernel) (same148 g)
    have h162 := convert b167 f162 p167_162 g (by decide +kernel) (same162 g)
    have h165 := convert b167 f165 p167_165 g (by decide +kernel) (same165 g)
    have h167 := convert b167 f167 p167_167 g (by decide +kernel) (same167 g)
    apply compactUpper b167 _ t167 f167 p167_167 g _ h167 (allRuns _ _ z167_0_4096)
    change [eval f148 g,eval f162 g,eval f165 g] = [get p167_148 (word b167 g),get p167_162 (word b167 g),get p167_165 (word b167 g)]
    rw [h148, h162, h165]

end Spin401
