import Case91
namespace Flat92
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81 PairBase78
set_option maxHeartbeats 900000
def isolated (g:Graph)(h:Axis):Prop:=∀i,i≠h→col g i%2≠col g h%2
theorem heavy (g:Graph)(h:Axis)(a:isolated g h):7≤value g h:=by
  have p(j:Axis)(hj:j∈plane h):4≤total V (defect g h j):=by
    have n:=((memCommon h h j).mp hj).1
    have q:=Parity81.pair g h j (Ne.symm n)
    have b:=a j n
    omega
  have v:=totalLe (plane h) _ _ p
  rw [const,seven]at v
  change 7*4≤crossing g h at v
  have q:crossing g h=4*value g h:=(column g h).1
  omega
theorem signature (g H:Graph)(h i:Axis)(a:isolated g h)(o:allOdd H)
    (c:value g i=5)(f:colCost g H i=0):
    i≠h ∧ ∀j,colCost g H j%2=if j=h then 1 else 0:=by
  have ne:i≠h:=by
    intro v;subst h
    have t:=heavy g i a;omega
  refine ⟨ne,?_⟩
  intro j
  have t:=a i ne
  have u:=Columns79.parity g H i
  have v:=Columns79.parity g H j
  have w:=Columns79.allParity H o i j
  by_cases y:j=h
  · subst j; rw [if_pos rfl];omega
  rw [if_neg y];have l:=a j y;omega
def positive (g:Graph)(t:Nat):Prop:=∀i H,Case91.Case g H i t 5→0<colCost g H i→False
theorem each (g:Graph)(f:free g)(n:edgeCount g=683)(d:scaled g=472)
    (p:Case91.Inputs g)(v:positive g 15)(w:positive g 17)
    (i:Axis)(l:least g i)(i5:value g i=5):
    ∃H,Star81.preferred g H i ∧ (distance g H=15 ∨ distance g H=17) ∧ colCost g H i=0:=by
  obtain ⟨K,k,r⟩:=p.start
  have a:=Case91.radius g K (by omega) d k p.prices
  obtain ⟨H,o,c⟩:=Star81.choose g K i k
  have q:=Column81.sameParity g H o.1.1 i
  have t:distance g H=15 ∨ distance g H=17:=by omega
  refine ⟨H,o,t,?_⟩
  by_cases no:colCost g H i=0
  · exact no
  have b:=Column81.bound g H i o
  have y:Case91.Case g H i (distance g H) 5:=⟨f,n,d,l,i5,o,rfl,by omega,by omega⟩
  rcases t with t|t <;>rw [t]at y
  · exact False.elim (v _ _ y (by omega))
  exact False.elim (w _ _ y (by omega))
#print axioms heavy
#print axioms signature
#print axioms each
end Flat92
