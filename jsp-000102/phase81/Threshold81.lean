import Column81
namespace Threshold81
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81
set_option maxHeartbeats 1300000
set_option maxRecDepth 4900
def least (g:Graph)(i:Axis):=∀j:Axis,value g i≤value g j

theorem argmin (g:Graph):∃i,least g i:=by
  have f(n:Nat)(x:∃i,value g i≤n):∃i,least g i:=by
    induction n with
    | zero=>obtain ⟨i,h⟩:=x;exact ⟨i,fun _=>by omega⟩
    | succ m ih=>
      by_cases a:∃i,value g i≤m
      · exact ih a
      obtain ⟨i,h⟩:=x
      refine ⟨i,fun j=>?_⟩
      have e:¬value g j≤m:=fun k=>a ⟨j,k⟩
      omega
  exact f (value g 0) ⟨0,Nat.le_refl _⟩

theorem list (g:Graph)(he:edgeCount g=683)(df:scaled g=8*53)(i:Axis)(h:least g i):
    let v:=value g i
    v=1 ∨ v=3 ∨ v=5 ∨ v=7 ∨ v=9 ∨ v=11 ∨ v=13:=by
  obtain ⟨n,a,_,c,b⟩:=physical g
  have t:=totalLe axes _ _ (fun j _=>h j)
  rw [const]at t
  change 8*value g i≤total axes (value g)at t
  have w:=b i
  omega

structure Board (g H:Graph)(i:Axis)(v z:Nat):Prop where
  leastCount: least g i
  count: value g i=v
  best: Star81.preferred g H i
  exactCost: distance g H=15
  vertical: colCost g H i=z
  bounded: z≤4 ∧ z≤v-2
  shore: ∀s R, Copy81.fixed R i s→15≤2*Shore81.edits g R i s+v
  gap: ∀s R, 0<z→Copy81.fixed R i s→15<2*Shore81.edits g R i s+v
  point: ∀x∈V, Star81.cost g H x≤4 ∧
    (diff g H x i=true→total (plane i) (fun a=>Charge79.D g H a x)≤2)
  budget: 4*(Boundary80.p z+z)+2*slots i (waste g H i)≤4*v+60
  overlap: z≤1→30≤slots i (Anchor81.commonSlot g H i)+2*v+4*z

theorem reduce (g:Graph)(i:Axis)(h:least g i)(v:value g i≤13)
    (u:∃H,Star81.nearest g H ∧ distance g H=15):
    ∃ H z, Board g H i (value g i) z:=by
  obtain ⟨R,o,q⟩:=u
  obtain ⟨H,p,hc⟩:=Star81.choose g R i o
  have e:distance g H=15:=hc.trans q
  have x:crossing g i=4*value g i:=(column g i).1
  have s:=short g H i p.1.1 (by omega) (by omega)
  refine ⟨H,colCost g H i,h,rfl,p,e,rfl,⟨s,Column81.bound g H i p⟩,?_,?_,Star81.endpoint g H i p,?_,?_⟩
  · intro b J f;simpa only [e] using Shore81.floor _ _ _ i b p.1 f
  · intro b J z f;simpa only [e] using Shore81.strict _ _ _ i b p z f
  · have t:=Budget81.price g H i p.1.1;omega
  intro z
  have t:=Anchor81.anchors g H i p z
  omega

-- Input rows are in physical coordinates, including inverse isometric images.
def covers (g:Graph)(v:Nat)(family:Graph→Prop):=
  ∀ i H z,Board g H i v z→∃ W,family W ∧ edgeCount W=15 ∧ Ledger80.represents g W

theorem close (g:Graph)(ok:free g)(he:edgeCount g=683)(df:scaled g=8*53)
    (near:∃H,Star81.nearest g H ∧ distance g H=15)
    (v:Nat)(small:v≤13)(family:Graph→Prop)
    (geometry:covers g v family)(eliminate:∀W,family W→Ledger80.rejected W)
    (i:Axis)(mn:least g i):value g i≠v:=by
  intro val
  obtain ⟨H,z,b⟩:=reduce _ _ mn (by omega) near
  have lo:Empty79.low g:=by rw [Empty79.low,←b.exactCost];exact b.best.1.2
  rw [val]at b
  obtain ⟨W,p,n,s⟩:=geometry _ _ _ b
  exact Ledger80.exclusion g W ok he df lo n (eliminate W p) s

def historical (g:Graph):=∀i,least g i→value g i≠1 ∧ value g i≠3 ∧ value g i≠11 ∧ value g i≠13
def checked (g:Graph)(v:Nat):=∃family,covers g v family ∧ ∀W,family W→Ledger80.rejected W

theorem fiftyFive (g:Graph)(ok:free g)(he:edgeCount g=683)
    (floor:8*53≤scaled g)
    (radius:scaled g=8*53→∃H,Star81.nearest g H ∧ distance g H=15)
    (old:scaled g=8*53→historical g)
    (five:scaled g=8*53→checked g 5)(seven:scaled g=8*53→checked g 7)
    (nine:scaled g=8*53→checked g 9) : 8*55≤scaled g:=by
  obtain ⟨n,t,b,_,_⟩:=physical g
  by_cases df:scaled g=8*53
  · obtain ⟨i,m⟩:=argmin g
    have l:=list _ he df _ m
    have a:=old df i m
    have r(v:Nat)(s:v≤13)(u:checked g v):value g i≠v:=by
      obtain ⟨f,c,j⟩:=u
      exact close g ok he df (radius df) v s f c j i m
    have e:=r 5 (by decide) (five df)
    have k:=r 7 (by decide) (seven df)
    have y:=r 9 (by decide) (nine df)
    omega
  omega

#print axioms reduce
#print axioms close
#print axioms fiftyFive
end Threshold81
