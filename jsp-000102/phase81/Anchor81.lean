import Parity81
namespace Anchor81
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81
open Charge79 (D)
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
def touches (g H:Graph)(i a:Axis)(x:Nat):=
  if mark g H i x then D g H a x else 0
def commonSlot (g H:Graph)(i a:Axis)(x:Nat):=
  (diff g H x a && diff g H (step x i) a).toNat

theorem incidence (g H:Graph)(i:Axis)(p:Star81.preferred g H i):
    slots i (touches g H i)≤4*colCost g H i:=by
  have h(x:Nat)(hx:x∈V):total (plane i) (fun a=>touches g H i a x)≤2*D g H i x:=by
    unfold touches mark
    cases e:diff g H x i
    · simp [const]
    simpa only [D,e,↓reduceIte,Bool.toNat_true,Nat.mul_one]
      using (Star81.endpoint g H i p x hx).2 e
  have b:=totalLe V _ _ h
  rw [swapTotals,scale]at b
  change slots i (touches g H i)≤2*Slot79.edits g H i at b
  rw [Columns79.price]at b
  omega

theorem account (g H:Graph)(i a:Axis)(x:Nat):
    D g H a x+D g H a (step x i)≤commonSlot g H i a x+waste g H i a x+
    touches g H i a x+touches g H i a (step x a)+
    touches g H i a (step x i)+touches g H i a (step (step x i) a):=by
  have key:∀u v w z:Bool,
      w.toNat+z.toNat≤(w && z).toNat+(overlap (u^^v) w z).toNat+
        (if u then w.toNat else 0)+(if v then w.toNat else 0)+
        (if u then z.toNat else 0)+(if v then z.toNat else 0):=by decide +kernel
  have e:mark g H i (step (step x i) a)=mark g H i (step x a):=by rw [commute,equalBit]
  unfold touches waste commonSlot
  rw [e,equalBit]
  simp only [D,diff,same]
  exact key _ _ _ _

theorem shared (g H:Graph)(i:Axis)(p:Star81.preferred g H i):
    4*part (plane i) (diff g H)≤slots i (commonSlot g H i)+slots i (waste g H i)+16*colCost g H i:=by
  have a(j:Axis):4*colCost g H j≤total V (commonSlot g H i j)+total V (waste g H i j)+
      4*total V (touches g H i j):=by
    have x:=totalLe V _ _ (fun y _=>account g H i j y)
    simp only [add]at x
    rw [repeatSum (fun z=>touches g H i j (step z j)) i] at x
    simp only [repeatSum]at x
    have b:=Columns79.price g H j
    change total V (D g H j)=_ at b
    omega
  have u:=totalLe (plane i) _ _ (fun j _=>a j)
  rw [scale,add,add,scale]at u
  change 4*part (plane i) (diff g H)≤slots i (commonSlot g H i)+slots i (waste g H i)+
    4*slots i (touches g H i) at u
  have v:=incidence g H i p
  omega

theorem anchors (g H:Graph)(i:Axis)(p:Star81.preferred g H i)
    (small:colCost g H i≤1):
    2*distance g H≤slots i (commonSlot g H i)+2*Parity81.value g i+4*colCost g H i:=by
  have u:=shared g H i p
  have b:=Budget81.price g H i p.1.1
  have c:=parts g H i
  have a:Boundary80.p 0=0 ∧ Boundary80.p 1=7:=by decide +kernel
  have k:colCost g H i=0 ∨ colCost g H i=1:=by omega
  have d:=(Parity81.column g i).1
  rcases k with k|k <;>rw [k] at b <;>omega
#print axioms anchors
end Anchor81
