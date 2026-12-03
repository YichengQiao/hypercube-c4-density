import Light79
namespace Empty79
open Core75 Fold75 Bound75 Repair75 Shared78 Inside79 Charge79 Slot79 Columns79
open PairBase78 (col isA)
set_option maxRecDepth 5700
set_option maxHeartbeats 1250000
def repairs (g:Graph)(R:Axis→Graph):=∀a,agrees g (R a) a ∧ oddShores (R a) a
def d (g:Graph)(R:Axis→Graph)(a:Axis):=distance g (R a)
def low (g:Graph):=∀h,allOdd h→15≤distance g h
def ties (g:Graph)(R:Axis→Graph)(i j k:Axis):=d g R i+d g R j+d g R k=30
-- Finite physical input. Neither this nor low is an axiom.
def excluded (g:Graph)(R:Axis→Graph):=∀i j k:Axis,i≠j→i≠k→j≠k→ties g R i j k→
  ∀H p q w,Tight79.Precise i j k g (R i) (R j) (R k) H p q w→
  volume (unite p q w)≠4 ∧ volume (unite p q w)≠5
theorem nullMark (p:Mark)(z:volume p=0)(x:Nat)(hx:x∈V):p x=false:=by
  have e:=Sites75.one V List.nodup_range x hx (fun y=>(p y).toNat)
  change (p x).toNat≤volume p at e
  rw [z] at e
  cases h:p x <;>simp [h] at *
theorem matched (g H r:Graph)(p:Mark)(a:Axis)(z:volume p=0)
    (fit:Pivot79.fit H r a p)(keep:agrees g r a)(len:distance g (Pivot79.switch H p)=15):
    (∀b,b≠a→colCost g H b=colCost g r b) ∧ distance g r+colCost g H a=15:=by
  have u(x:Nat)(hx:x∈V)(b:Axis):slope p x b=false:=by
    simp [slope,nullMark p z x hx,nullMark p z _ (small x b hx)]
  constructor
  · intro b hb;apply totalCong;intro x hx
    have v:x∈V:=(List.mem_filter.mp hx).1
    simp [diff,fit x v b hb,u x v]
  have y:=horizontal g r H p a fit keep
  have eq:edits g (Pivot79.switch H p) a=edits g H a:=by
    apply totalCong;intro x hx;simp [D,diff,Pivot79.onSwitch,u x hx]
  rw [eq,price,len] at y
  omega
structure Result (g:Graph)(R:Axis→Graph)(i j k:Axis)(H:Graph):Prop where
  odd:allOdd H
  dist:distance g H=15
  ci:d g R i+colCost g H i=15
  cj:d g R j+colCost g H j=15
  ck:d g R k+colCost g H k=15
  shared:∀a,a≠i→colCost g H a=colCost g (R i) a
  out:∀a,a≠i→a≠j→a≠k→colCost g H a=0
theorem support (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(tie:ties g R i j k):
    ∃H,Result g R i j k H:=by
  obtain ⟨H,a,b,c,v⟩:=Tight79.equality _ _ _ ij ik jk _ _ _ _ (q i).2 (q j).2 (q k).2 prior tie
  have f:=ext i j k ij ik jk tie H a b c v
  have e:=v.shapes
  dsimp only at e
  have z:volume (unite a b c)=0:=by omega
  have w:=Rigidity79.share _ _ _ v.ex
  have x:=matched _ _ _ _ _ (show volume a=0 by omega) v.fit1 (q i).1 v.h1
  have y:=matched _ _ _ _ _ (show volume b=0 by omega) v.fit2 (q j).1 v.h2
  have t:=matched _ _ _ _ _ (show volume c=0 by omega) v.fit3 (q k).1 v.h3
  refine ⟨H,v.odd,v.h0,x.2,y.2,t.2,x.1,?_⟩
  intro u h1 h2 h3
  let l:=Pivot79.outside i j k
  have m:u∈l:=by simp [l,Pivot79.outside,h1,h2,h3,Sites75.member]
  have u0:=Sites75.one l (Sites75.nodup.filter _) u m (edits g H)
  have rr:total l (edits g H)=2*volume (unite a b c):=
    (Rigidity79.forced _ _ _ _ _ _ _ _ _ _ _ ij ik jk v tie (q i).1 (q j).1 (q k).1).2.2.2
  rw [rr,z,price]at u0
  omega
theorem overlap (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (i j k l:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(il:i≠l)(jl:j≠l)(kl:k≠l)
    (a:ties g R i j k)(b:ties g R i j l):d g R k=15 ∧ d g R l=15:=by
  obtain ⟨H,h⟩:=support g R q prior ext _ _ _ ij ik jk a
  obtain ⟨J,j0⟩:=support g R q prior ext _ _ _ ij il jl b
  have H0:=h.ck
  have a1:=h.shared k (Ne.symm ik)
  have b1:=j0.shared k (Ne.symm ik)
  have c1:=j0.out k (Ne.symm ik) (Ne.symm jk) kl
  unfold ties at *;omega
#print axioms support
#print axioms overlap
end Empty79
