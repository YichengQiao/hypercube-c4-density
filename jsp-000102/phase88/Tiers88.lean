import Slack86
import Parity81
namespace Tiers88
open Core75 Fold75 Degree75 Shared78 Defect80 Exchange85 Subset85 Slack86
def equal (g W:Graph):= Q (on (union g W))=0 ∧ totalP (price (union g W) dn)=0 ∧
  totalP (canc (A g W))=0
theorem zero (g W:Graph)(o:free g)(h:Ledger80.represents g W)
  (e:edgeCount g=683)(t:edgeCount W=15)
  (b:scaled g+48*edgeCount (M g W)=8*103):equal g W:=by
  have z:=budget g W o h e
  unfold equal
  omega
theorem optimal (g W:Graph)(o:free g)(h:Ledger80.represents g W)
  (e:edgeCount g=683)(t:edgeCount W=15)(r:edgeCount (M g W)=7)
  (floor:8*57≤scaled g)(reject:scaled g=8*61→¬equal g W):
   scaled g=8*57∨scaled g=8*59:=by
  have z:=budget g W o h e
  obtain ⟨n,a,p,_⟩:=Parity81.physical g
  have no:scaled g≠8*61:=by
    intro x
    exact reject x (zero _ _ o h e t (by omega))
  omega
#print axioms zero
#print axioms optimal
end Tiers88
