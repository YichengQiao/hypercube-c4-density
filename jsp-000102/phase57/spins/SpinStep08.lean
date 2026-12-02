import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p163_3 : View := ⟨[0],c3⟩
private def p163_108 : View := ⟨[0,2,6],c108⟩
private def p163_110 : View := ⟨[0,3],c110⟩
private def p163_158 : View := ⟨[0,2,3,4,5,6,9],c158⟩
private def p163_159 : View := ⟨[1,0,2,6,7,8],c159⟩
private def p163_163 : View := ⟨[1,2,3,4,5,6,7,8,9],c163⟩
def b163 : List Nat := [65,3,66,68,71,96,97,101,102,1088]
def t163 : List View := [p163_3,p163_108,p163_110,p163_158,p163_159]
private theorem z163_0_128 : Good (check t163 p163_163) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z163_128_128 : Good (check t163 p163_163) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z163_256_128 : Good (check t163 p163_163) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z163_384_128 : Good (check t163 p163_163) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z163_512_128 : Good (check t163 p163_163) 512 128 := fromRun _ _ _ (by decide +kernel)
private theorem z163_640_128 : Good (check t163 p163_163) 640 128 := fromRun _ _ _ (by decide +kernel)
private theorem z163_768_128 : Good (check t163 p163_163) 768 128 := fromRun _ _ _ (by decide +kernel)
private theorem z163_896_128 : Good (check t163 p163_163) 896 128 := fromRun _ _ _ (by decide +kernel)
private theorem z163_0_256 : Good (check t163 p163_163) 0 256 := joinRuns _ 0 128 128 z163_0_128 z163_128_128
private theorem z163_256_256 : Good (check t163 p163_163) 256 256 := joinRuns _ 256 128 128 z163_256_128 z163_384_128
private theorem z163_512_256 : Good (check t163 p163_163) 512 256 := joinRuns _ 512 128 128 z163_512_128 z163_640_128
private theorem z163_768_256 : Good (check t163 p163_163) 768 256 := joinRuns _ 768 128 128 z163_768_128 z163_896_128
private theorem z163_0_512 : Good (check t163 p163_163) 0 512 := joinRuns _ 0 256 256 z163_0_256 z163_256_256
private theorem z163_512_512 : Good (check t163 p163_163) 512 512 := joinRuns _ 512 256 256 z163_512_256 z163_768_256
private theorem z163_0_1024 : Good (check t163 p163_163) 0 1024 := joinRuns _ 0 512 512 z163_0_512 z163_512_512
theorem ok163 (g : Nat → Bool) : score [f003,f108,f110,f158,f159] g ≤ eval f163 g :=
  by
    have h3 := convert b163 f003 p163_3 g (by decide +kernel) (same3 g)
    have h108 := convert b163 f108 p163_108 g (by decide +kernel) (same108 g)
    have h110 := convert b163 f110 p163_110 g (by decide +kernel) (same110 g)
    have h158 := convert b163 f158 p163_158 g (by decide +kernel) (same158 g)
    have h159 := convert b163 f159 p163_159 g (by decide +kernel) (same159 g)
    have h163 := convert b163 f163 p163_163 g (by decide +kernel) (same163 g)
    apply compactUpper b163 _ t163 f163 p163_163 g _ h163 (allRuns _ _ z163_0_1024)
    change [eval f003 g,eval f108 g,eval f110 g,eval f158 g,eval f159 g] = [get p163_3 (word b163 g),get p163_108 (word b163 g),get p163_110 (word b163 g),get p163_158 (word b163 g),get p163_159 (word b163 g)]
    rw [h3, h108, h110, h158, h159]

end Spin401
