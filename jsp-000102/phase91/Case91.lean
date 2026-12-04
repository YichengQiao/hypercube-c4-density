import Cases85
import Rows91
namespace Case91
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
structure Case (g H:Graph)(i:Axis)(t v:Nat):Prop where
  good:free g
  size:edgeCount g=683
  defect:scaled g=472
  leastV:least g i
  count:value g i=v
  near:Star81.preferred g H i
  cost:distance g H=t
  vertical:colCost g H i≤v-2
  flat:colCost g H i=0 → slots i (Anchor81.commonSlot g H i)+2*v=2*t
def closed (g:Graph)(t v z:Nat):Prop:=∀i H,Case g H i t v→colCost g H i≠z
def projected (g:Graph):=∀i H,least g i→value g i≤13→Star81.preferred g H i→
    19≤distance g H→edgeCount g≤682 ∨
      ∃u b,free u ∧ edgeCount u=edgeCount g ∧ Ledger80.represents u (Rows91.word b)
theorem radius (g K:Graph)(sz:683≤edgeCount g)(d:scaled g=472)
    (h:Star81.nearest g K)(p:projected g):distance g K≤17:=by
  obtain ⟨i,m⟩:=argmin g
  obtain ⟨H,o,c⟩:=Star81.choose g K i h
  obtain ⟨n,a,z,b,j⟩:=physical g
  have u:=totalLe axes _ _ (fun l _=>m l)
  rw [const]at u
  change 8*value g i≤total axes (value g)at u
  have t:=j i
  have w:=Column81.sameParity g H o.1.1 i
  by_cases big:19≤distance g H
  · rcases p i H m (by omega) o big with k|⟨s,y,f,l,e⟩
    · omega
    have v:=Rows91.lastTwo s y f e
    omega
  omega
structure Inputs (g:Graph):Prop where
  start:∃K,Star81.nearest g K ∧ 15≤distance g K
  prices:projected g
  short1:closed g 15 1 0
  long1:closed g 17 1 0
  arm15:closed g 15 3 1
  arm17:closed g 17 3 1
theorem left (g:Graph)(f:free g)(n:edgeCount g=683)(d:scaled g=472)
    (p:Inputs g):∃i H t v,Case g H i t v ∧ (t=15 ∨ t=17) ∧
     ((v=3 ∧ colCost g H i=0) ∨ (5≤v ∧ v≤13 ∧ v%2=1)):=by
  obtain ⟨K,k,r⟩:=p.start
  have a:=radius g K (by omega) d k p.prices
  obtain ⟨i,m⟩:=argmin g
  obtain ⟨H,o,c⟩:=Star81.choose g K i k
  obtain ⟨l,e,_,b,j⟩:=physical g
  have u:=totalLe axes _ _ (fun j _=>m j)
  rw [const]at u
  change 8*value g i≤total axes (value g)at u
  have x:=Column81.sameParity g H o.1.1 i
  have y:=j i
  have z:=Column81.bound _ _ _ o
  have v:Case g H i (distance g H) (value g i):=
    ⟨f,n,d,m,rfl,o,rfl,z,Rows82.flat _ _ _ o.1.1⟩
  have w:distance g H=15 ∨ distance g H=17:=by omega
  refine ⟨i,H,_,_,v,w,?_⟩
  have no (t a q:Nat)(b:closed g t a q)(u:distance g H=t)(l:value g i=a):
       colCost g H i≠q:=by rw [l,u] at v;exact b i H v
  by_cases h:value g i=1
  · rcases w with w|w
    · have q:=no _ _ _ p.short1 w h;omega
    have q:=no _ _ _ p.long1 w h;omega
  by_cases l:value g i=3
  · rcases w with w|w
    · have q:=no _ _ _ p.arm15 w l;omega
    have q:=no _ _ _ p.arm17 w l;omega
  omega
theorem five (g:Graph)(f:free g)(n:edgeCount g=683)(d:scaled g=472)
    (p:Inputs g)(b:closed g 15 3 0)(c:closed g 17 3 0):
    (∀i,5≤value g i) ∧ ∃i H t v,Case g H i t v ∧ (t=15 ∨ t=17) ∧
       5≤v ∧ v≤13 ∧ v%2=1 ∧ (t=15→colCost g H i≤4):=by
  obtain ⟨i,H,t,v,y,l,a⟩:=left _ f n d p
  rcases a with ⟨a,z⟩|a
  · rcases l with l|l
    · rw [a,l] at y; exact False.elim (b _ _ y z)
    rw [a,l] at y; exact False.elim (c _ _ y z)
  have h:=y.count
  refine ⟨fun j=>Nat.le_trans (by omega) (y.leastV j),i,H,t,v,y,l,a.1,a.2.1,a.2.2,?_⟩
  intro q
  have e:=y.cost
  have r:crossing g i=4*value g i:=(column g i).1
  exact Budget81.short _ _ _ y.near.1.1 (by omega) (by omega)
#print axioms radius
#print axioms left
#print axioms five
end Case91
