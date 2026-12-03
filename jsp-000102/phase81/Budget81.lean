import Projected81

namespace Budget81
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Defect80
set_option maxHeartbeats 1400000
set_option maxRecDepth 4900

-- Count a projected edge once per corner. The cut is measured on both copies.
def slots (i:Axis)(q:Axis→Nat→Nat):=total (plane i) fun a=>total V (q a)
def crossing (g:Graph)(i:Axis):=slots i (defect g i)
def overlap (c a b:Bool):=if c then (a && b) else (a || b)
def waste (g H:Graph)(i:Axis)(a:Axis)(x:Nat):=
    (overlap (slope (mark g H i) x a) (diff g H x a) (diff g H (step x i) a)).toNat

theorem localEq (g H:Graph)(i a:Axis)(p:a∈plane i)(x:Nat)(hx:x∈V)(ho:allOdd H):
    defect g i a x + Charge79.D g H a x + Charge79.D g H a (step x i) =
    (slope (mark g H i) x a).toNat + 2*waste g H i a x:=by
  have ne:=Ne.symm ((memCommon i i a).mp p).1
  have test:∀u v w z U V W Z:Bool,even (U,V,W,Z)=false →
      let c:=(u^^U)^^(v^^V)
      let a:=w^^W
      let b:=z^^Z
      (even (u,v,w,z)).toNat+a.toNat+b.toNat=c.toNat+2*(overlap c a b).toNat:=by decide +kernel
  unfold defect;rw [if_neg ne]
  exact test _ _ _ _ _ _ _ _ (ho _ hx i a ne)

theorem balance (g H:Graph)(i:Axis)(ho:allOdd H):
    crossing g i + 4*part (plane i) (diff g H) =
    2*part (plane i) (slope (mark g H i))+2*slots i (waste g H i):=by
  let f:=mark g H i
  have h(a:Axis)(ha:a∈plane i):
      total V (defect g i a)+4*colCost g H a=
      total V (fun x=>(slope f x a).toNat)+2*total V (waste g H i a):=by
    have z:=totalCong V _ _ (fun x hx=>localEq g H i a ha x hx ho)
    rw [add,add,add,scale,repeatSum]at z
    have v:=Columns79.price g H a
    change total V (Charge79.D g H a)=_ at v
    rw [v]at z
    unfold f;omega
  have w:=totalCong (plane i) _ _ h
  rw [add,add,scale,scale,swapTotals (plane i) V (fun a x=>(slope f x a).toNat)]at w
  change crossing g i+4*part (plane i) (diff g H)=total V (Boundary78.rate (plane i) f)+_ at w
  rw [Boundary78.double]at w
  exact w

theorem price (g H:Graph)(i:Axis)(ho:allOdd H):
    4*(Boundary80.p (colCost g H i)+colCost g H i)+2*slots i (waste g H i) ≤
      crossing g i+4*distance g H:=by
  have a:=balance g H i ho
  have b:=parts g H i
  have c:=boundary g H i
  omega

theorem short (g H:Graph)(i:Axis)(ho:allOdd H)(T:distance g H≤15)(small:crossing g i≤4*13):
    colCost g H i≤4:=by
  have a:=parts g H i
  have b:=price g H i ho
  have test:∀k:Fin 16,Boundary80.p k.val+k.val≤28→k.val≤4:=by decide +kernel
  have q:Boundary80.p (colCost g H i)+colCost g H i≤28:=by omega
  exact test ⟨colCost g H i,by omega⟩ q

theorem nine (g H:Graph)(i:Axis)(ho:allOdd H)(T:distance g H=15)(v:crossing g i=36):
    let z:=colCost g H i
    let u:=slots i (waste g H i)
    z≤4 ∧ (z=4→u=0) ∧ (z=3→u≤8) ∧ (z=2→u≤20) :=by
  have a:=short g H i ho (by omega) (by omega)
  have b:=price g H i ho
  have t:Boundary80.p 2=12 ∧ Boundary80.p 3=17 ∧ Boundary80.p 4=20:=by decide +kernel
  refine ⟨a,?_,?_,?_⟩ <;> intro h <;> rw [h] at b <;> omega

#print axioms balance
#print axioms price
#print axioms short
#print axioms nine
end Budget81
