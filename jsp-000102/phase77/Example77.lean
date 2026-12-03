import Board77
import Data77
import Merit77
namespace Example77
open Board77 Demo77
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
theorem optimum:
    (∀ g,free g→agrees g seed.testBit 0→count g edges≤675) ∧
    free winner.testBit ∧ agrees winner.testBit seed.testBit 0 ∧ count winner.testBit edges=675:=by
  have b:valid seed.testBit 0 675 prices=true:=by native_decide
  exact ⟨fun g f h=>upper _ _ _ h f prices _ b,isFree _ (by native_decide),
       isMatch _ _ _ (by native_decide),by native_decide⟩
theorem reaches: Core75.free winner.testBit ∧ Merit77.score (Core75.on winner.testBit) 7 false=1366:=by
  have h:∀ x:Fin 256,∀ i j:Core75.Axis, i≠j →
    ¬(Core75.on winner.testBit x.val i=true ∧ Core75.on winner.testBit x.val j=true ∧
      Core75.on winner.testBit (Core75.step x.val i) j=true ∧
      Core75.on winner.testBit (Core75.step x.val j) i=true):=by native_decide
  exact ⟨fun x v=>h ⟨x,v⟩,by native_decide⟩
#print axioms optimum
#print axioms reaches
end Example77
