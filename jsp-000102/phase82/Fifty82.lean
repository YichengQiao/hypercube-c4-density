import Rows82
import Threshold81
namespace Fifty82
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
set_option maxHeartbeats 950000

structure Case (g H:Graph)(i:Axis)(t v:Nat):Prop where
  good:free g
  size:edgeCount g=683
  defect:scaled g=440
  leastV:least g i
  count:value g i=v
  near:Star81.preferred g H i
  cost:distance g H=t
  vertical:colCost g H i≤v-2
  flat:colCost g H i=0 → slots i (Anchor81.commonSlot g H i)+2*v=2*t

def closed (g:Graph)(t v:Nat):Prop:=∀i H,¬Case g H i t v

theorem reduce (g K:Graph)(i:Axis)(o:free g)(e:edgeCount g=683)(d:scaled g=440)
     (m:least g i)(n:Star81.nearest g K):
    ∃H,Case g H i (distance g K) (value g i):=by
  obtain ⟨H,q,t⟩:=Star81.choose g K i n
  exact ⟨H,o,e,d,m,rfl,q,t,Column81.bound _ _ _ q,
    fun u=>by rw [←t];exact Rows82.flat _ _ _ q.1.1 u⟩

theorem remaining (g:Graph)(o:free g)(e:edgeCount g=683)(d:scaled g=440)
    (radius:∃K,Star81.nearest g K ∧ (distance g K=15 ∨ distance g K=17))
    (high:∀v,v≤13→v%2=1→closed g 17 v)
    (one:closed g 15 1)(three:closed g 15 3):
    (∀i,5≤value g i) ∧ ∃i H, Case g H i 15 (value g i) ∧ value g i≤13 ∧
         colCost g H i≤4:=by
  obtain ⟨K,p,t⟩:=radius
  obtain ⟨i,m⟩:=argmin g
  obtain ⟨H,b⟩:=reduce g K i o e d m p
  obtain ⟨n,a,_,c,j⟩:=physical g
  have u:=totalLe axes _ _ (fun k _=>m k)
  rw [const]at u
  change 8*value g i≤total axes (value g)at u
  have w:=j i
  have h:value g i≤13:=by omega
  have y:value g i%2=1:=by omega
  rcases t with t|t <;>rw [t]at b
  · have l:value g i≠1:=by intro k;rw [k]at b;exact one i H b
    have r:value g i≠3:=by intro k;rw [k]at b;exact three i H b
    have f:=b.cost
    have z:crossing g i=4*value g i:=(column g i).1
    exact ⟨fun k=>Nat.le_trans (by omega) (m k),i,H,b,h,
      short g H i b.near.1.1 (by omega) (by omega)⟩
  · exact False.elim (high _ h y i H b)
#print axioms reduce
#print axioms remaining
end Fifty82
