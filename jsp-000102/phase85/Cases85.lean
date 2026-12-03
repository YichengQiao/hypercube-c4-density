import Rows82
import Threshold81
namespace Cases85
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
set_option maxHeartbeats 950000

structure Case (g H:Graph)(i:Axis)(t v:Nat):Prop where
  good:free g
  size:edgeCount g=683
  defect:scaled g=456
  leastV:least g i
  count:value g i=v
  near:Star81.preferred g H i
  cost:distance g H=t
  vertical:colCost g H i≤v-2
  flat:colCost g H i=0 → slots i (Anchor81.commonSlot g H i)+2*v=2*t

def closed (g:Graph)(t v:Nat):Prop:=∀i H,¬Case g H i t v

theorem reduce (g K:Graph)(i:Axis)(o:free g)(e:edgeCount g=683)(d:scaled g=456)
     (m:least g i)(n:Star81.nearest g K):
    ∃H,Case g H i (distance g K) (value g i):=by
  obtain ⟨H,q,t⟩:=Star81.choose g K i n
  exact ⟨H,o,e,d,m,rfl,q,t,Column81.bound _ _ _ q,
    fun u=>by rw [←t];exact Rows82.flat _ _ _ q.1.1 u⟩

structure Inputs (g:Graph):Prop where
  radius:∃K,Star81.nearest g K ∧ (distance g K=15 ∨ distance g K=17)
  one:closed g 15 1
  three:closed g 15 3
  single:closed g 17 1
  triple:closed g 17 3
  upper:closed g 17 11
  top:closed g 17 13

theorem remaining (g:Graph)(o:free g)(e:edgeCount g=683)(d:scaled g=456)(p:Inputs g):
    (∀i,5≤value g i) ∧ ∃i H, (Case g H i 15 (value g i) ∧ value g i≤13) ∨
      (Case g H i 17 (value g i) ∧ (value g i=5 ∨ value g i=7 ∨ value g i=9)):=by
  obtain ⟨K,k,t⟩:=p.radius
  obtain ⟨i,m⟩:=argmin g
  obtain ⟨H,b⟩:=reduce g K i o e d m k
  obtain ⟨n,a,_,c,j⟩:=physical g
  have u:=totalLe axes _ _ (fun l _=>m l)
  rw [const]at u
  change 8*value g i≤total axes (value g)at u
  have w:=j i
  have h:value g i≤13:=by omega
  have y:value g i%2=1:=by omega
  have deny (r l:Nat)(eq:distance g K=r)(cl:closed g r l):value g i≠l:=by
    intro q
    rw [eq,q] at b
    exact cl i H b
  rcases t with t|t
  · have l:=deny _ _ t p.one
    have r:=deny _ _ t p.three
    rw [t]at b
    exact ⟨fun l=>Nat.le_trans (by omega) (m l),i,H,Or.inl ⟨b,h⟩⟩
  · have l:=deny _ _ t p.single
    have r:=deny _ _ t p.triple
    have g1:=deny _ _ t p.upper
    have g2:=deny _ _ t p.top
    rw [t]at b
    exact ⟨fun l=>Nat.le_trans (by omega) (m l),i,H,Or.inr ⟨b,by omega⟩⟩
theorem fiveSeven (g:Graph)(o:free g)(e:edgeCount g=683)(d:scaled g=456)
   (p:Inputs g)(nine:closed g 17 9):
    (∀i,5≤value g i) ∧ ∃i H, (Case g H i 15 (value g i) ∧ value g i≤13) ∨
      (Case g H i 17 (value g i) ∧ (value g i=5 ∨ value g i=7)):=by
  obtain ⟨m,i,H,k⟩:=remaining g o e d p
  refine ⟨m,i,H,?_⟩
  rcases k with k|⟨x,y|y|y⟩
  · exact .inl k
  · exact .inr ⟨x,.inl y⟩
  · exact .inr ⟨x,.inr y⟩
  · rw [y] at x; exact False.elim (nine i H x)
#print axioms fiveSeven
#print axioms reduce
#print axioms remaining
end Cases85
