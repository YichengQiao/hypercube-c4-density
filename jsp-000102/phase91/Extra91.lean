import Sectors76
namespace Extra91
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Sectors76
set_option maxHeartbeats 1500000
def miss (d:Nat):=(5-d)*(5-d)
private theorem tiny (xs:List Nat)(f:Nat→Nat):
    let q:=total xs (fun x=>charge (f x))
    let a:=total xs (fun x=>miss (f x))
    (q≤2→a≤q) ∧ (q≤5→a≤q+1) ∧ (q≤8→a≤q+3):=by
  induction xs with
  | nil=>simp [total]
  | cons x xs ih=>
    have v(d:Nat):10≤charge d ∨ miss d≤charge d ∨
        (charge d=3 ∧ miss d=4) ∨ (charge d=6 ∧ miss d=9):=by
      by_cases a:5≤d
      · have b:5-d=0:=by omega
        right;left;simp [miss,b]
      have h:d=0∨d=1∨d=2∨d=3∨d=4:=by omega
      rcases h with h|h|h|h|h <;> subst d <;> decide
    have u:=v (f x)
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem bound (r:Graph)(k:Axis)(odd:oddShores r k)(p:Nat)
    (e:Q (on r)+Q (fold (on r) k)=4+6*p)(budget:Q (on r)+p≤10):
    total V (fun x=>(5-atV (on r) x)*(5-atV (on r) x)) ≤ Q (on r)+p+1:=by
  let E:=on r
  let F:=fold E k
  let d:=fun x=>miss (atV E x)
  change total V d≤Q E+p+1
  change Q E+Q F=4+6*p at e
  change Q E+p≤10 at budget
  have q:=tiny V (atV E)
  change (Q E≤2→total V d≤Q E) ∧ (Q E≤5→total V d≤Q E+1) ∧ (Q E≤8→total V d≤Q E+3)at q
  by_cases a:p=1
  · let cost:=fun s=>shoreQ E k s+shoreQ F k s
    have both (H:Lab):shoreQ H k true+shoreQ H k false=Q H:=splitShore k true _
    have l:=both E
    have w:=both F
    have b(s u:Bool):2*sectorQ E k s u≤cost s ∧ cost s%6=2:=by
      have t:=bounds r k odd s u
      change _ ∧ _ ∧ 2*(sectorQ E k s u+sectorQ F k s (!u))=cost s ∧ cost s%6=2 ∧ _ at t
      omega
    have total0:cost true+cost false=10:=by unfold cost;omega
    have little (s:Bool)(h:cost s=2):total (shore k s) d≤shoreQ E k s:=by
      have t:shoreQ E k s≤2:=by unfold cost at h;omega
      exact (tiny (shore k s) (atV E)).1 t
    have big (s:Bool)(h:cost s=8):total (shore k s) d≤shoreQ E k s+2:=by
      have t(u:Bool):total (part k s u) d≤sectorQ E k s u+1:=by
        have z:=b s u
        have l:sectorQ E k s u≤5:=by omega
        exact (tiny (part k s u) (atV E)).2.1 l
      have c:=t true
      have v:=t false
      have i:sectorQ E k s true+sectorQ E k s false=shoreQ E k s:=splitPart _ _ true _
      have j:total (part k s true) d+total (part k s false) d=total (shore k s) d:=splitPart _ _ true _
      omega
    have cut:total (shore k true) d+total (shore k false) d=total V d:=splitShore _ true _
    have x:=b true true
    have y:=b false true
    have i:=little true
    have j:=little false
    have t:=big true
    have u:=big false
    omega
  omega
#print axioms bound
end Extra91
