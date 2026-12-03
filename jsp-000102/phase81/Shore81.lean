import Copy81

namespace Shore81
open Core75 Fold75 Shared78 Degree75 Project80 Columns79 Budget81 Defect80 Copy81
open Charge79 (D)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
def arc (g H:Graph)(i:Axis)(s:Bool)(a:Axis)(x:Nat):=
  if x.testBit i.val=s then D g H a x else 0
def edits (g H:Graph)(i:Axis)(s:Bool):=slots i (arc g H i s)/2

theorem halves (g H:Graph)(i:Axis)(s:Bool):slots i (arc g H i s)=2*edits g H i s:=by
  have q(a:Axis)(ha:a∈plane i):total V (arc g H i s a)=2*total V (PairBase78.half (arc g H i s a) a):=by
    apply PairBase78.double
    intro x
    simp only [arc,D,diff,same,Edge76.stay x a i ((memCommon i i a).mp ha).1]
  have e:=totalCong (plane i) _ _ q
  rw [scale]at e
  change slots i (arc g H i s)=2*_ at e
  unfold edits;omega

theorem freeColumn (g H:Graph)(i:Axis)(s:Bool):colCost g (copy g H i s) i=0:=by
  let r:=copy g H i s
  have eq:on r=lift g H i s:=unpack _ (steadyLift _ _ _ _)
  change colCost g r i=0
  have v:=Columns79.price g r i
  unfold Slot79.edits D diff at v
  simp only [eq,vertical,Bool.xor_self,Bool.toNat_false,const,Nat.mul_zero]at v
  omega

theorem cost (g H:Graph)(i:Axis)(s:Bool):
    distance g (copy g H i s)≤2*edits g H i s+Parity81.value g i:=by
  let r:=copy g H i s
  have eq:on r=lift g H i s:=unpack _ (steadyLift _ _ _ _)
  have keep:colCost g r i=0:=freeColumn g H i s
  have b(a:Axis)(ha:a∈plane i):4*colCost g r a≤
      4*total V (arc g H i s a)+total V (defect g i a):=by
    have ai:=((memCommon i i a).mp ha).1
    have t(x:Nat):D g r a x+D g r a (step x i)≤2*(arc g H i s a x+arc g H i s a (step x i))+defect g i a x:=by
      have test:∀u v w z k:Bool,
        (w^^k).toNat+(z^^(if u=v then !k else k)).toNat≤2*(w^^k).toNat+(even (u,v,w,z)).toNat ∧
        (w^^(if u=v then !k else k)).toNat+(z^^k).toNat≤2*(z^^k).toNat+(even (u,v,w,z)).toNat:=by decide +kernel
      have flip:∀u v:Bool, (!u)=v ↔ u≠v:=by decide +kernel
      simp only [arc,D,diff,eq,lift,layer,fold,Edge76.bit,flip,twice,commute x i a,same,
        defect,if_neg ai,if_neg (Ne.symm ai),↓reduceIte]
      by_cases h:x.testBit i.val=s
      · simp only [if_pos h,if_neg (show ¬x.testBit i.val≠s from fun w=>w h),Nat.add_zero]
        exact (test _ _ _ _ _).1
      simp only [if_neg h,if_pos h,Nat.zero_add]
      exact (test _ _ _ _ _).2
    have x:=totalLe V _ _ (fun y _=>t y)
    simp only [add,scale,repeatSum]at x
    have h:=Columns79.price g r a
    change total V (D g r a)=_ at h
    omega
  have t:=totalLe (plane i) _ _ b
  rw [scale,add,scale]at t
  change 4*part (plane i) (diff g r)≤4*slots i (arc g H i s)+crossing g i at t
  have a:=halves g H i s
  have d:=(Parity81.column g i).1
  have w:=parts g r i
  change distance g r≤_
  omega

theorem floor (g R H:Graph)(i:Axis)(s:Bool)(h:Star81.nearest g H)(a:fixed R i s):
    distance g H≤2*edits g R i s+Parity81.value g i:=
  Nat.le_trans (h.2 _ (odd g R i s a)) (cost g R i s)
theorem strict (g R H:Graph)(i:Axis)(s:Bool)(h:Star81.preferred g H i)
    (nonzero:0<colCost g H i)(a:fixed R i s):
    distance g H<2*edits g R i s+Parity81.value g i:=by
  have u:=odd g R i s a
  have v:=h.1.2 _ u
  have t:=cost g R i s
  by_cases e:distance g (copy g R i s)=distance g H
  · have z:=h.2 _ u e
    rw [freeColumn]at z
    omega
  omega

theorem split (g H:Graph)(i:Axis):
    edits g H i false+edits g H i true+colCost g H i=distance g H:=by
  have k(a:Axis):total V (arc g H i false a)+total V (arc g H i true a)=2*colCost g H a:=by
    rw [←Columns79.price,←add]
    apply totalCong
    intro x _
    unfold arc;cases x.testBit i.val <;>simp
  have q:=totalCong (plane i) _ _ (fun a _=>k a)
  rw [add,scale]at q
  change slots i (arc g H i false)+slots i (arc g H i true)=2*part (plane i) (diff g H)at q
  rw [halves,halves]at q
  have a:=parts g H i
  omega

theorem limit (g H:Graph)(i:Axis)(h:Star81.preferred g H i)(z:0<colCost g H i):
    colCost g H i+1≤Parity81.value g i ∧
    (distance g H%2=Parity81.value g i%2→colCost g H i+2≤Parity81.value g i):=by
  have f(s:Bool):fixed H i s:=fun x hx _ a b ne _ _=>h.1.1 x hx a b ne
  have a:=strict g H H i true h z (f true)
  have b:=strict g H H i false h z (f false)
  have t:=split g H i
  omega
#print axioms strict
#print axioms limit
#print axioms floor
end Shore81
