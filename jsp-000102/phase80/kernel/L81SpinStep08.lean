import L81SpinTables

namespace Spin491
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p147_146 : View := ⟨[0,1],c146⟩
private def p147_147 : View := ⟨[1],c147⟩
def b147 : List Nat := [771,1283]
def t147 : List View := [p147_146]
private theorem z147_0_4 : Good (check t147 p147_147) 0 4 := fromRun _ _ _ (by decide +kernel)
theorem ok147 (g : Nat → Bool) : score [f146] g ≤ eval f147 g :=
  by
    have h146 := convert b147 f146 p147_146 g (by decide +kernel) (same146 g)
    have h147 := convert b147 f147 p147_147 g (by decide +kernel) (same147 g)
    apply compactUpper b147 _ t147 f147 p147_147 g _ h147 (allRuns _ _ z147_0_4)
    change [eval f146 g] = [get p147_146 (word b147 g)]
    rw [h146]

end Spin491
