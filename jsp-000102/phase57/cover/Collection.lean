import Row371
import Row372
import Row373
import Row374
import Row376
import Row377
import Row378
import Row905
import Row919
import Row920
import Row922
import Row927
import Row928
import Row930
import Row2058
import Row2059
import Row2060
import Row2061
import Row2062
import Row2063
import Row2064
import Row2065
import Row2066
import Row3433
import Row3436
import Row3456
import Row3457
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def certified : List Priced := [priced371,priced372,priced373,priced374,priced376,priced377,priced378,priced905,priced919,priced920,priced922,priced927,priced928,priced930,priced2058,priced2059,priced2060,priced2061,priced2062,priced2063,priced2064,priced2065,priced2066,priced3433,priced3436,priced3456,priced3457]
theorem certified_ids : certified.map Priced.index=[371,372,373,374,376,377,378,905,919,920,922,927,928,930,2058,2059,2060,2061,2062,2063,2064,2065,2066,3433,3436,3456,3457] := rfl
theorem excludes_listed (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬ (∃ t∈certified, ∃ m : Nat→Nat, PhysicalRelabel m ∧ Syndrome t.switches (pull m g)) := by
  rintro ⟨t,_,m,hm,hs⟩
  exact orbit_exclusion t h4 g hd hc hm hs
#print axioms certified_ids
#print axioms excludes_listed
end Cover57
