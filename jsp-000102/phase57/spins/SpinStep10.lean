import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p165_9 : View := ⟨[0],c9⟩
private def p165_41 : View := ⟨[1,3,0,7],c41⟩
private def p165_115 : View := ⟨[4,0],c115⟩
private def p165_143 : View := ⟨[1,2,4,0],c143⟩
private def p165_150 : View := ⟨[5,0,7,8],c150⟩
private def p165_151 : View := ⟨[6,0,7,9],c151⟩
private def p165_165 : View := ⟨[1,2,3,4,5,6,7,8,9],c165⟩
def b165 : List Nat := [79,64,68,71,74,77,78,1088,1093,1094]
def t165 : List View := [p165_9,p165_41,p165_115,p165_143,p165_150,p165_151]
private theorem z165_0_128 : Good (check t165 p165_165) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z165_128_128 : Good (check t165 p165_165) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z165_256_128 : Good (check t165 p165_165) 256 128 := fromRun _ _ _ (by decide +kernel)
private theorem z165_384_128 : Good (check t165 p165_165) 384 128 := fromRun _ _ _ (by decide +kernel)
private theorem z165_512_128 : Good (check t165 p165_165) 512 128 := fromRun _ _ _ (by decide +kernel)
private theorem z165_640_128 : Good (check t165 p165_165) 640 128 := fromRun _ _ _ (by decide +kernel)
private theorem z165_768_128 : Good (check t165 p165_165) 768 128 := fromRun _ _ _ (by decide +kernel)
private theorem z165_896_128 : Good (check t165 p165_165) 896 128 := fromRun _ _ _ (by decide +kernel)
private theorem z165_0_256 : Good (check t165 p165_165) 0 256 := joinRuns _ 0 128 128 z165_0_128 z165_128_128
private theorem z165_256_256 : Good (check t165 p165_165) 256 256 := joinRuns _ 256 128 128 z165_256_128 z165_384_128
private theorem z165_512_256 : Good (check t165 p165_165) 512 256 := joinRuns _ 512 128 128 z165_512_128 z165_640_128
private theorem z165_768_256 : Good (check t165 p165_165) 768 256 := joinRuns _ 768 128 128 z165_768_128 z165_896_128
private theorem z165_0_512 : Good (check t165 p165_165) 0 512 := joinRuns _ 0 256 256 z165_0_256 z165_256_256
private theorem z165_512_512 : Good (check t165 p165_165) 512 512 := joinRuns _ 512 256 256 z165_512_256 z165_768_256
private theorem z165_0_1024 : Good (check t165 p165_165) 0 1024 := joinRuns _ 0 512 512 z165_0_512 z165_512_512
theorem ok165 (g : Nat → Bool) : score [f009,f041,f115,f143,f150,f151] g ≤ eval f165 g :=
  by
    have h9 := convert b165 f009 p165_9 g (by decide +kernel) (same9 g)
    have h41 := convert b165 f041 p165_41 g (by decide +kernel) (same41 g)
    have h115 := convert b165 f115 p165_115 g (by decide +kernel) (same115 g)
    have h143 := convert b165 f143 p165_143 g (by decide +kernel) (same143 g)
    have h150 := convert b165 f150 p165_150 g (by decide +kernel) (same150 g)
    have h151 := convert b165 f151 p165_151 g (by decide +kernel) (same151 g)
    have h165 := convert b165 f165 p165_165 g (by decide +kernel) (same165 g)
    apply compactUpper b165 _ t165 f165 p165_165 g _ h165 (allRuns _ _ z165_0_1024)
    change [eval f009 g,eval f041 g,eval f115 g,eval f143 g,eval f150 g,eval f151 g] = [get p165_9 (word b165 g),get p165_41 (word b165 g),get p165_115 (word b165 g),get p165_143 (word b165 g),get p165_150 (word b165 g),get p165_151 (word b165 g)]
    rw [h9, h41, h115, h143, h150, h151]

end Spin401
