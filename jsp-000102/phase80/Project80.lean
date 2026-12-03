import Boundary80
import Totals79
namespace Project80
open Core75 Fold75 Degree75 Bound75 Shared78 Columns79 Inside79
open BaseTri78 (single)
set_option maxHeartbeats 650000
set_option maxRecDepth 4300
abbrev plane (i:Axis):=common i i
theorem seven (i:Axis):(plane i).length=7:=by
  have h:∀j:Axis,(plane j).length=7:=by decide +kernel
  exact h i
theorem separate (f:Axis→Nat)(i:Axis):total (plane i) f+f i=total axes f:=by
  have z:total axes (fun a=>if a=i then f a else 0)=f i:=by
    rw [pick _ Sites75.nodup,if_pos (Sites75.member i)]
  unfold plane common;rw [filtered,←z,←add]
  apply totalCong;intro a _;by_cases h:a=i <;>simp [h]
theorem parts (g H:Graph)(i:Axis):part (plane i) (diff g H)+colCost g H i=distance g H:=by
  rw [←distEq];exact separate (single (diff g H)) i
def inside (f:Mark):Lab:=fun x a=>f x && f (step x a)
def both (u v:Lab):Lab:=fun x a=>u x a && v x a
theorem arm (f:Mark)(a:Axis):Square79.arm f a=2*single (inside f) a:=by
  unfold single Edge76.lower;rw [filtered]
  exact PairBase78.double (twiceIn f a) a (by intro x;simp [twiceIn,twice,Bool.and_comm])
theorem measure (f:Mark)(l:List Axis):
    part l (slope f)+2*part l (inside f)=l.length*volume f:=by
  have t(a:Axis):single (slope f) a+2*single (inside f) a=volume f:=by
    have e(x:Nat):(slope f x a).toNat+2*twiceIn f a x=Charge79.N f a x:=by
      unfold Charge79.N slope twiceIn;cases f x <;>cases f (step x a) <;>decide
    have c:=totalCong V _ _ (fun x _=>e x)
    rw [add,scale,Charge79.both] at c
    have v:=Boundary78.double [a] f
    have k:=arm f a
    simp only [Boundary78.rate,part,total,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero] at v
    change total V (fun x=>(slope f x a).toNat)=2*single (slope f) a at v
    change _ + 2*Square79.arm f a=_ at c
    omega
  have e:=totalCong l _ _ (fun a _=>t a)
  rw [add,scale,const] at e
  exact e
theorem inner (i:Axis)(f:Mark)(z:volume f≤32):part (plane i) (inside f)≤Gauge78.E (volume f):=by
  have b:=leAll i i (inside f)
  have c:=Charge79.totalI f z
  have u:=totalCong axes _ _ (fun a _=>arm f a)
  rw [scale] at u
  change Charge79.sum (twiceIn f)=2*part axes (inside f) at u
  unfold plane;omega
theorem charge (l:List Axis)(g H r:Graph)(f:Mark)
    (eq:∀x∈V,∀a∈l,diff H r x a=slope f x a):
    part l (diff g r)+2*part l (both (diff g H) (slope f))=
    part l (diff g H)+part l (slope f):=by
  have test:∀a b c:Bool,(a^^c).toNat+2*((a^^b)&&(b^^c)).toNat=
      (a^^b).toNat+(b^^c).toNat:=by decide +kernel
  unfold part;rw [←scale,←add,←add]
  apply totalCong;intro a ha;rw [←scale,←add,←add]
  apply totalCong;intro x hx
  simp only [both,←eq _ (List.mem_filter.mp hx).1 a ha,diff]
  exact test _ _ _
theorem toward (i:Axis)(g H r:Graph)(f:Mark)(eq:potential i i (diff H r) f):
    distance g (Pivot79.switch H f)≤distance g r+colCost g H i+volume f:=by
  let B:=Pivot79.switch H f
  have t:=parts g B i
  have j:=parts g r i
  have v:part (plane i) (diff g B)=part (plane i) (diff g r):=by
    apply eqC;intro x hx a ha
    simp only [diff,B,Pivot79.onSwitch,←eq x hx a ha]
    cases on g x a <;>cases on H x a <;>cases on r x a <;>rfl
  have q:colCost g B i≤colCost g H i+single (slope f) i:=by
    unfold colCost single;rw [←add]
    apply totalLe;intro x _
    simp only [diff,B,Pivot79.onSwitch]
    cases on g x i <;>cases on H x i <;>cases slope f x i <;>decide
  have z:single (slope f) i≤volume f:=slopeLe _ _
  change distance g B≤_
  omega
#print axioms toward
end Project80
