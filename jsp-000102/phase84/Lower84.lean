import Residual83
namespace Lower84
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81
open Fifty82 (Case closed)
set_option maxHeartbeats 1150000
def size (g H:Graph)(i:Axis):=min (Shore81.edits g H i false) (Shore81.edits g H i true)
def slice (g:Graph)(v m:Nat):=∃ H i, Case g H i 15 v ∧ colCost g H i=0 ∧ size g H i=m

theorem bounds (g:Graph)(v m:Nat)(p:slice g v m):
    15≤2*m+v ∧ m≤7 ∧ ∃H i,Case g H i 15 v ∧ colCost g H i=0 ∧
    size g H i=m ∧ slots i (Anchor81.commonSlot g H i)+2*v=30:=by
  obtain ⟨H,i,c,z,r⟩:=p
  have f(s:Bool):Copy81.fixed H i s:=fun x v _ a b h _ _=>c.near.1.1 x v a b h
  have a:=Shore81.floor g H H i true c.near.1 (f true)
  have b:=Shore81.floor g H H i false c.near.1 (f false)
  have t:=Shore81.split g H i
  have u:=c.count
  have w:=c.cost
  have n:=r
  unfold size at n
  exact ⟨by omega,by omega,H,i,c,z,r,c.flat z⟩

-- A row can be refuted outright or transferred to an earlier flat row.
def descent (g:Graph)(v:Nat):=∀m,15≤2*m+v→m≤7→slice g v m→∃k,k<m ∧ slice g v k
def vertical (g:Graph)(v b:Nat):=∀i H,Case g H i 15 v→colCost g H i≤b→colCost g H i=0

theorem empty (g:Graph)(v:Nat)(step:descent g v)(m:Nat):¬slice g v m:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    intro h
    obtain ⟨a,b,_⟩:=bounds _ _ _ h
    obtain ⟨k,l,w⟩:=step m a b h
    exact ih k l w

structure Previous (g:Graph):Prop where
  radius:∃K,Star81.nearest g K ∧ (distance g K=15 ∨ distance g K=17)
  high:∀v,v≤13→v%2=1→closed g 17 v
  one:closed g 15 1
  three:closed g 15 3
  five:closed g 15 5
  eleven:closed g 15 11
  top:closed g 15 13

theorem nine (g:Graph)(ok:free g)(e:edgeCount g=683)(d:scaled g=440)
    (p:Previous g)(s:vertical g 7 3)(f:descent g 7):
    ∃i H,Case g H i 15 9 ∧ colCost g H i≤4:=by
  obtain ⟨_,i,H,t,z⟩:=Residual83.remaining g ok e d p.radius p.high p.one p.three p.five p.eleven p.top
  rcases z with ⟨w,h⟩|⟨w,h⟩ <;>rw [w]at t
  · exact False.elim (empty g 7 f _ ⟨H,i,t,s i H t h,rfl⟩)
  exact ⟨i,H,t,h⟩

theorem fiftySeven (g:Graph)(ok:free g)(e:edgeCount g=683)
    (floor:8*55≤scaled g)(prev:scaled g=440→Previous g)
    (arm7:vertical g 7 3)(flat7:descent g 7)
    (arm9:vertical g 9 4)(flat9:descent g 9):8*57≤scaled g:=by
  obtain ⟨n,t,b,_,_⟩:=physical g
  by_cases x:scaled g=440
  · obtain ⟨i,H,c,z⟩:=nine g ok e x (prev x) arm7 flat7
    exact False.elim (empty g 9 flat9 _ ⟨H,i,c,arm9 i H c z,rfl⟩)
  omega
#print axioms bounds
#print axioms empty
#print axioms nine
#print axioms fiftySeven
end Lower84
