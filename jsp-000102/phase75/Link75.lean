import Repair75
import Exact75
import Strict75
import Facet75

namespace Link75

theorem original (g:Full62.Graph) (sq:Full62.free g) (k:Full62.Axis)
    (ok:Repair75.extendable g k):Light71.edgeCount g≤682 :=
  (Repair75.sharp k).1 g sq ok

#print axioms original
end Link75
