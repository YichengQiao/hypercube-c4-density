import Threshold81
namespace Panel82
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81
open Pivot79 (switch onSwitch oddSwitch)
open Charge79 (D)
set_option maxHeartbeats 1000000
set_option maxRecDepth 5200

def side (i:Axis)(s:Bool)(u:Nat→Bool):=fun x=>u x && (x.testBit i.val==s)
def flip (H:Graph)(i:Axis)(s:Bool)(u:Nat→Bool):= switch H (side i s u)
def admitted (g H:Graph)(i:Axis)(u:Nat→Bool):=
   (∀x∈V,u (step x i)=u x) ∧ (∀x∈V,u x=true→diff g H x i=true)

theorem vertical (g H:Graph)(i:Axis)(s:Bool)(u:Nat→Bool)(p:admitted g H i u):
    2*colCost g (flip H i s u) i+volume u=2*colCost g H i:=by
  have b(x:Nat)(v:x∈V):D g (flip H i s u) i x+(u x).toNat=D g H i x:=by
    have t:=p.2 x v
    have key:∀g h u t s:Bool,(u=true→(g^^h)=true) →
        (g^^(h^^((u && (t==s))^^(u && ((!t)==s))))).toNat+u.toNat=(g^^h).toNat:=by decide +kernel
    simp only [D,diff,flip,onSwitch,slope,side,Edge76.bit,p.1 x v]
    exact key _ _ _ _ _ t
  have z:=totalCong V _ _ b
  rw [add]at z
  change Slot79.edits g (flip H i s u) i +volume u=Slot79.edits g H i at z
  rw [Columns79.price,Columns79.price]at z
  exact z

theorem pay (g H:Graph)(i:Axis)(s:Bool)(u:Nat→Bool)(p:admitted g H i u)
    (h:Star81.preferred g H i)(live:0<volume u):
    2*part (plane i) (diff g H)+volume u+4 ≤ 2*part (plane i) (diff g (flip H i s u)):=by
  let K:=flip H i s u
  have v:2*colCost g K i+volume u=2*colCost g H i:=vertical _ _ _ _ _ p
  have o:allOdd K:=oddSwitch H _ h.1.1
  have f:=h.1.2 K o
  have a:=parts g H i
  have b:=parts g K i
  have c:=Column81.sameParity g H h.1.1 i
  have d:=Column81.sameParity g K o i
  change _≤2*part (plane i) (diff g K)
  by_cases tie:distance g K=distance g H
  · have cap:=h.2 K o tie
    omega
  omega

theorem move (g H:Graph)(i a:Axis)(s:Bool)(u:Nat→Bool)(x:Nat)(ne:a≠i):
    diff g (flip H i s u) x a =
      (diff g H x a ^^ (slope u x a && (x.testBit i.val==s))):=by
  simp only [diff,flip,onSwitch,slope,side,Edge76.stay x a i ne]
  have key:∀p q r s t:Bool,
      (p^^(q^^((r&&t)^^(s&&t))))=((p^^q)^^((r^^s)&&t)):=by decide +kernel
  exact key _ _ _ _ _
#print axioms pay
end Panel82
