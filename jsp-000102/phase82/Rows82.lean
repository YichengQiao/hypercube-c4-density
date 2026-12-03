import Component82
namespace Rows82
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81 Panel82
set_option maxHeartbeats 900000
theorem flat (g H:Graph)(i:Axis)(o:allOdd H)(e:colCost g H i=0):
    slots i (Anchor81.commonSlot g H i)+2*Parity81.value g i=2*distance g H:=by
  have off(x:Nat)(hx:x∈V):mark g H i x=false:=by
    have w:=Component82.lower V (Charge79.D g H i) x hx
    have u:=Columns79.price g H i
    change total V (Charge79.D g H i)=_ at u
    have z:Charge79.D g H i x=0:=by omega
    change (mark g H i x).toNat=0 at z
    cases t:mark g H i x <;>simp_all
  have h(a:Axis)(ha:a∈plane i):
      total V (Defect80.defect g i a)+2*total V (Anchor81.commonSlot g H i a)=4*colCost g H a:=by
    have t(x:Nat)(hx:x∈V):
        Defect80.defect g i a x+2*Anchor81.commonSlot g H i a x=
        Charge79.D g H a x+Charge79.D g H a (step x i):=by
      have eq:=localEq g H i a ha x hx o
      simp only [waste,slope,off x hx,off _ (small x a hx)] at eq
      unfold Charge79.D Anchor81.commonSlot at *
      cases b:diff g H x a <;> cases c:diff g H (step x i) a <;>
        simp [b,c,overlap]at eq ⊢ <;>omega
    have w:=totalCong V _ _ t
    rw [add,scale,add,repeatSum]at w
    have u:=Columns79.price g H a
    change total V (Charge79.D g H a)=_ at u
    omega
  have t:=totalCong (plane i) _ _ h
  rw [add,scale,scale]at t
  change crossing g i+2*slots i (Anchor81.commonSlot g H i)=4*part (plane i) (diff g H) at t
  have w:=parts g H i
  have x:= (Parity81.column g i).1
  omega
#print axioms flat
end Rows82
