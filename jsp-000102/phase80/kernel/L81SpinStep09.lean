import L81SpinTables

namespace Spin491
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p148_14 : View := ⟨[0],c14⟩
private def p148_147 : View := ⟨[0],c147⟩
private def p148_148 : View := ⟨[],c148⟩
def b148 : List Nat := [1283]
def t148 : List View := [p148_14,p148_147]
private theorem z148_0_2 : Good (check t148 p148_148) 0 2 := fromRun _ _ _ (by decide +kernel)
theorem ok148 (g : Nat → Bool) : score [f014,f147] g ≤ eval f148 g :=
  by
    have h14 := convert b148 f014 p148_14 g (by decide +kernel) (same14 g)
    have h147 := convert b148 f147 p148_147 g (by decide +kernel) (same147 g)
    have h148 := convert b148 f148 p148_148 g (by decide +kernel) (same148 g)
    apply compactUpper b148 _ t148 f148 p148_148 g _ h148 (allRuns _ _ z148_0_2)
    change [eval f014 g,eval f147 g] = [get p148_14 (word b148 g),get p148_147 (word b148 g)]
    rw [h14, h147]

end Spin491
