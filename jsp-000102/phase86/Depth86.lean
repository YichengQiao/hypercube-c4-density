import Cases85
import Slack86
namespace Depth86
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
structure Inputs (g:Graph):Prop extends Cases85.Inputs g where
  nine:Cases85.closed g 17 9
  seven:Cases85.closed g 17 7
  five:Cases85.closed g 17 5
theorem fifteen (g:Graph)(ok:free g)(e:edgeCount g=683)(d:scaled g=456)(p:Inputs g):
    (∀a,5≤value g a) ∧ ∃i H,Cases85.Case g H i 15 (value g i) ∧ value g i≤13 ∧
         colCost g H i≤4:=by
  obtain ⟨m,i,H,b⟩:=Cases85.fiveSeven g ok e d p.toInputs p.nine
  refine ⟨m,i,H,?_⟩
  rcases b with ⟨u,h⟩|⟨u,w|w⟩
  · have t:=u.cost
    have x:crossing g i=4*value g i:=(column g i).1
    exact ⟨u,h,short g H i u.near.1.1 (by omega) (by omega)⟩
  · rw [w]at u;exact False.elim (p.five i H u)
  · rw [w]at u;exact False.elim (p.seven i H u)
theorem allClosest (g H:Graph)(ok:free g)(e:edgeCount g=683)(d:scaled g=456)
    (p:Inputs g)(h:Star81.nearest g H):distance g H=15:=by
  obtain ⟨_,i,K,c,_,_⟩:=fifteen g ok e d p
  have a:=c.near.1.2 H h.1
  have b:=h.2 K c.near.1.1
  have t:=c.cost
  omega
def scores (g:Graph):=∀(v:Nat),v≤13→v%2=1→∀i H,least g i→value g i=v→
    Star81.preferred g H i→17≤distance g H→3*edgeCount g≤2048
theorem ceiling (g K:Graph)(d:scaled g=456)(h:Star81.nearest g K)
    (f:17≤distance g K)(p:scores g):edgeCount g≤681:=by
  obtain ⟨i,m⟩:=argmin g
  obtain ⟨H,o,c⟩:=Star81.choose g K i h
  obtain ⟨n,a,z,b,j⟩:=physical g
  have u:=totalLe axes _ _ (fun l _=>m l)
  rw [const]at u
  change 8*value g i≤total axes (value g)at u
  have t:=j i
  have e:=p (value g i) (by omega) (by omega) i H m rfl o (by omega)
  omega
#print axioms ceiling
#print axioms fifteen
#print axioms allClosest
end Depth86
