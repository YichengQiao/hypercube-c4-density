import Panel82
namespace Load82
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81 Panel82
open Charge79 (D)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def paySlot (g H:Graph)(i:Axis)(u:Nat→Bool)(b:Bool)(a:Axis)(x:Nat):=
  (slope u x a && (diff g H x a==b) && (diff g H (step x i) a==b)).toNat
def load (g H:Graph)(i:Axis)(u:Nat→Bool)(b:Bool):=slots i (paySlot g H i u b)

theorem lane (g H:Graph)(i a:Axis)(ne:a≠i)(u:Nat→Bool)(p:admitted g H i u)
    (x:Nat)(v:x∈V):
    let K:=fun b=>flip H i b u
    D g (K true) a x+D g (K false) a x+
      D g (K true) a (step x i)+D g (K false) a (step x i)+2*paySlot g H i u true a x =
      2*(D g H a x+D g H a (step x i)+paySlot g H i u false a x):=by
  have test:∀p q s t:Bool,
      (p^^(s&&(t==true))).toNat+(p^^(s&&(t==false))).toNat+
      (q^^(s&&((!t)==true))).toNat+(q^^(s&&((!t)==false))).toNat+
      2*(s && (p==true) && (q==true)).toNat=
      2*(p.toNat+q.toNat+(s && (p==false) && (q==false)).toNat):=by decide +kernel
  have sw:slope u (step x i) a=slope u x a:=by
    unfold slope;rw [commute x i a,p.1 _ v,p.1 _ (small x a v)]
  simp only [D,Panel82.move _ _ _ _ _ _ _ ne,sw,Edge76.bit,paySlot]
  exact test _ _ _ _

theorem delta (g H:Graph)(i:Axis)(u:Nat→Bool)(p:admitted g H i u):
    2*part (plane i) (diff g (flip H i true u))+
    2*part (plane i) (diff g (flip H i false u))+load g H i u true=
    4*part (plane i) (diff g H)+load g H i u false:=by
  have m(a:Axis)(ha:a∈plane i):
      2*colCost g (flip H i true u) a+2*colCost g (flip H i false u) a+
        total V (paySlot g H i u true a)=4*colCost g H a+total V (paySlot g H i u false a):=by
    have r:=totalCong V _ _ (lane g H i a ((memCommon i i a).mp ha).1 u p)
    simp only [add,scale,repeatSum] at r
    have h(L:Graph):total V (D g L a)=2*colCost g L a:=Columns79.price _ _ _
    simp only [h]at r
    omega
  have t:=totalCong (plane i) _ _ m
  simp only [add,scale]at t
  exact t

theorem subset (g H:Graph)(i:Axis)(u:Nat→Bool)(p:admitted g H i u)
    (min:Star81.preferred g H i)(live:0<volume u):
    2*volume u+8+load g H i u true≤load g H i u false:=by
  have a:=pay g H i true _ p min live
  have b:=pay g H i false _ p min live
  have c:=delta g H i _ p
  omega
#print axioms subset
end Load82
