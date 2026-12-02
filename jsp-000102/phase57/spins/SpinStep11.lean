import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p166_4 : View := ⟨[0],c4⟩
private def p166_36 : View := ⟨[2,0,5,6],c36⟩
private def p166_161 : View := ⟨[1,2,0,4,7,8,10,11],c161⟩
private def p166_164 : View := ⟨[1,0,3,4,6,7,8,9],c164⟩
private def p166_166 : View := ⟨[1,2,3,4,5,6,7,8,9,10,11],c166⟩
def b166 : List Nat := [66,3,64,68,71,74,96,101,102,1088,1093,1094]
def t166 : List View := [p166_4,p166_36,p166_161,p166_164]
private theorem z166_0_128 : Good (check t166 p166_166) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_128_128 : Good (check t166 p166_166) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_256_128 : Good (check t166 p166_166) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_384_128 : Good (check t166 p166_166) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_512_128 : Good (check t166 p166_166) 512 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_640_128 : Good (check t166 p166_166) 640 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_768_128 : Good (check t166 p166_166) 768 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_896_128 : Good (check t166 p166_166) 896 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_1024_128 : Good (check t166 p166_166) 1024 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_1152_128 : Good (check t166 p166_166) 1152 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_1280_128 : Good (check t166 p166_166) 1280 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_1408_128 : Good (check t166 p166_166) 1408 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_1536_128 : Good (check t166 p166_166) 1536 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_1664_128 : Good (check t166 p166_166) 1664 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_1792_128 : Good (check t166 p166_166) 1792 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_1920_128 : Good (check t166 p166_166) 1920 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_2048_128 : Good (check t166 p166_166) 2048 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_2176_128 : Good (check t166 p166_166) 2176 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_2304_128 : Good (check t166 p166_166) 2304 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_2432_128 : Good (check t166 p166_166) 2432 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_2560_128 : Good (check t166 p166_166) 2560 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_2688_128 : Good (check t166 p166_166) 2688 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_2816_128 : Good (check t166 p166_166) 2816 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_2944_128 : Good (check t166 p166_166) 2944 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_3072_128 : Good (check t166 p166_166) 3072 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_3200_128 : Good (check t166 p166_166) 3200 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_3328_128 : Good (check t166 p166_166) 3328 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_3456_128 : Good (check t166 p166_166) 3456 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_3584_128 : Good (check t166 p166_166) 3584 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_3712_128 : Good (check t166 p166_166) 3712 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_3840_128 : Good (check t166 p166_166) 3840 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_3968_128 : Good (check t166 p166_166) 3968 128 := fromRun _ _ _ (by decide +kernel)
private theorem z166_0_256 : Good (check t166 p166_166) 0 256 := joinRuns _ 0 128 128 z166_0_128 z166_128_128
private theorem z166_256_256 : Good (check t166 p166_166) 256 256 := joinRuns _ 256 128 128 z166_256_128 z166_384_128
private theorem z166_512_256 : Good (check t166 p166_166) 512 256 := joinRuns _ 512 128 128 z166_512_128 z166_640_128
private theorem z166_768_256 : Good (check t166 p166_166) 768 256 := joinRuns _ 768 128 128 z166_768_128 z166_896_128
private theorem z166_1024_256 : Good (check t166 p166_166) 1024 256 := joinRuns _ 1024 128 128 z166_1024_128 z166_1152_128
private theorem z166_1280_256 : Good (check t166 p166_166) 1280 256 := joinRuns _ 1280 128 128 z166_1280_128 z166_1408_128
private theorem z166_1536_256 : Good (check t166 p166_166) 1536 256 := joinRuns _ 1536 128 128 z166_1536_128 z166_1664_128
private theorem z166_1792_256 : Good (check t166 p166_166) 1792 256 := joinRuns _ 1792 128 128 z166_1792_128 z166_1920_128
private theorem z166_2048_256 : Good (check t166 p166_166) 2048 256 := joinRuns _ 2048 128 128 z166_2048_128 z166_2176_128
private theorem z166_2304_256 : Good (check t166 p166_166) 2304 256 := joinRuns _ 2304 128 128 z166_2304_128 z166_2432_128
private theorem z166_2560_256 : Good (check t166 p166_166) 2560 256 := joinRuns _ 2560 128 128 z166_2560_128 z166_2688_128
private theorem z166_2816_256 : Good (check t166 p166_166) 2816 256 := joinRuns _ 2816 128 128 z166_2816_128 z166_2944_128
private theorem z166_3072_256 : Good (check t166 p166_166) 3072 256 := joinRuns _ 3072 128 128 z166_3072_128 z166_3200_128
private theorem z166_3328_256 : Good (check t166 p166_166) 3328 256 := joinRuns _ 3328 128 128 z166_3328_128 z166_3456_128
private theorem z166_3584_256 : Good (check t166 p166_166) 3584 256 := joinRuns _ 3584 128 128 z166_3584_128 z166_3712_128
private theorem z166_3840_256 : Good (check t166 p166_166) 3840 256 := joinRuns _ 3840 128 128 z166_3840_128 z166_3968_128
private theorem z166_0_512 : Good (check t166 p166_166) 0 512 := joinRuns _ 0 256 256 z166_0_256 z166_256_256
private theorem z166_512_512 : Good (check t166 p166_166) 512 512 := joinRuns _ 512 256 256 z166_512_256 z166_768_256
private theorem z166_1024_512 : Good (check t166 p166_166) 1024 512 := joinRuns _ 1024 256 256 z166_1024_256 z166_1280_256
private theorem z166_1536_512 : Good (check t166 p166_166) 1536 512 := joinRuns _ 1536 256 256 z166_1536_256 z166_1792_256
private theorem z166_2048_512 : Good (check t166 p166_166) 2048 512 := joinRuns _ 2048 256 256 z166_2048_256 z166_2304_256
private theorem z166_2560_512 : Good (check t166 p166_166) 2560 512 := joinRuns _ 2560 256 256 z166_2560_256 z166_2816_256
private theorem z166_3072_512 : Good (check t166 p166_166) 3072 512 := joinRuns _ 3072 256 256 z166_3072_256 z166_3328_256
private theorem z166_3584_512 : Good (check t166 p166_166) 3584 512 := joinRuns _ 3584 256 256 z166_3584_256 z166_3840_256
private theorem z166_0_1024 : Good (check t166 p166_166) 0 1024 := joinRuns _ 0 512 512 z166_0_512 z166_512_512
private theorem z166_1024_1024 : Good (check t166 p166_166) 1024 1024 := joinRuns _ 1024 512 512 z166_1024_512 z166_1536_512
private theorem z166_2048_1024 : Good (check t166 p166_166) 2048 1024 := joinRuns _ 2048 512 512 z166_2048_512 z166_2560_512
private theorem z166_3072_1024 : Good (check t166 p166_166) 3072 1024 := joinRuns _ 3072 512 512 z166_3072_512 z166_3584_512
private theorem z166_0_2048 : Good (check t166 p166_166) 0 2048 := joinRuns _ 0 1024 1024 z166_0_1024 z166_1024_1024
private theorem z166_2048_2048 : Good (check t166 p166_166) 2048 2048 := joinRuns _ 2048 1024 1024 z166_2048_1024 z166_3072_1024
private theorem z166_0_4096 : Good (check t166 p166_166) 0 4096 := joinRuns _ 0 2048 2048 z166_0_2048 z166_2048_2048
theorem ok166 (g : Nat → Bool) : score [f004,f036,f161,f164] g ≤ eval f166 g :=
  by
    have h4 := convert b166 f004 p166_4 g (by decide +kernel) (same4 g)
    have h36 := convert b166 f036 p166_36 g (by decide +kernel) (same36 g)
    have h161 := convert b166 f161 p166_161 g (by decide +kernel) (same161 g)
    have h164 := convert b166 f164 p166_164 g (by decide +kernel) (same164 g)
    have h166 := convert b166 f166 p166_166 g (by decide +kernel) (same166 g)
    apply compactUpper b166 _ t166 f166 p166_166 g _ h166 (allRuns _ _ z166_0_4096)
    change [eval f004 g,eval f036 g,eval f161 g,eval f164 g] = [get p166_4 (word b166 g),get p166_36 (word b166 g),get p166_161 (word b166 g),get p166_164 (word b166 g)]
    rw [h4, h36, h161, h164]

end Spin401
