import Distance78
import Shrink78
import Join78
namespace Unique78
open Shared78 Core75 Fold75 Bound75 Repair75
theorem close (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:Repair3 g r i)(v:Repair3 g s j):
    ∃h,allOdd h ∧ distance g h≤12:=
  glued Shrink78.shrink Join78.noEven Common78.full g r s sq big i j ne u v
theorem unique (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (prior:∀h,allOdd h→13≤distance g h)
    (i j:Axis)(u:Repair3 g r i)(v:Repair3 g s j):i=j:=
  uniqueAxis Shrink78.shrink Join78.noEven Common78.full g r s sq big prior i j u v
#print axioms close
#print axioms unique
end Unique78
