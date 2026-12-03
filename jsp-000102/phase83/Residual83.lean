import Loss83
import Fifty82
namespace Residual83
open Core75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
open Fifty82 (Case closed)
set_option maxHeartbeats 950000

def branch (g:Graph)(z n:Nat):=∀(i:Axis)(H:Graph),
    Case g H i 15 5→colCost g H i=z→
    min (Shore81.edits g H i true) (Shore81.edits g H i false)=n→False

theorem splitFive (g:Graph)
    (vertical:∀i H,Case g H i 15 5→colCost g H i=0)
    (nested:branch g 0 5)(six:branch g 0 6)(pair:branch g 0 7):closed g 15 5:=by
  intro i H c
  have e:=vertical i H c
  have f(s:Bool):Copy81.fixed H i s:=fun x v _ a b h _ _=>c.near.1.1 x v a b h
  have p:=Shore81.floor g H H i true c.near.1 (f true)
  have q:=Shore81.floor g H H i false c.near.1 (f false)
  have r:=Shore81.split g H i
  have u:=c.count
  have v:=c.cost
  let n:=min (Shore81.edits g H i true) (Shore81.edits g H i false)
  have k:n=5 ∨ n=6 ∨ n=7:=by unfold n;omega
  rcases k with k|k|k
  · exact nested i H c e k
  · exact six i H c e k
  · exact pair i H c e k

theorem remaining (g:Graph)(o:free g)(e:edgeCount g=683)(d:scaled g=440)
    (radius:∃K,Star81.nearest g K ∧ (distance g K=15 ∨ distance g K=17))
    (high:∀v,v≤13→v%2=1→closed g 17 v)
    (one:closed g 15 1)(three:closed g 15 3)
    (five:closed g 15 5)(eleven:closed g 15 11)(top:closed g 15 13):
    (∀i,7≤value g i) ∧ ∃i H,Case g H i 15 (value g i) ∧
    ((value g i=7 ∧ colCost g H i≤3) ∨ (value g i=9 ∧ colCost g H i≤4)):=by
  obtain ⟨m,i,H,c,l,z⟩:=Fifty82.remaining g o e d radius high one three
  obtain ⟨n,_,_,_,j⟩:=physical g
  have a:=j i
  have b:=m i
  have deny(k:Nat)(w:closed g 15 k):value g i≠k:=by
    intro r;rw [r]at c;exact w i H c
  have f:=deny _ five
  have p:=deny _ eleven
  have q:=deny _ top
  have k:value g i=7 ∨ value g i=9:=by omega
  refine ⟨fun l=>Nat.le_trans (by omega) (c.leastV l),i,H,c,?_⟩
  rcases k with k|k
  · left;refine ⟨k,?_⟩
    have x:=Budget81.price g H i c.near.1.1
    have t:=c.cost
    have h:crossing g i=4*value g i:=(column g i).1
    by_cases u:colCost g H i=4
    · rw [u]at x
      have r:Boundary80.p 4=20:=by decide +kernel
      omega
    omega
  right;exact ⟨k,z⟩
#print axioms splitFive
#print axioms remaining
end Residual83
