import Sectors76
namespace Center91
open Core75 Fold75 Degree75 Bound75 Sites75 Field76
set_option maxHeartbeats 1800000
def deficit (E:Lab)(k:Axis)(x:Nat):=
  total axes (fun i=>if i=k then 0 else 5-atV E (step x i))
def fee (E:Lab)(k:Axis)(x:Nat)(j:Axis):=((fold E k x j) ^^ E x k).toNat
theorem bound (r:Graph)(k:Axis)(o:oddShores r k)(x:Nat)(hx:x∈V)
    (ceiling:∀y∈V,atV (on r) y≤6):
    7+total (H k) (fee (on r) k x) ≤3*degH (on r) k x+deficit (on r) k x:=by
  let E:=on r
  have od:Odd E k x:=fun a u b v ne=>o x (List.mem_range.mp hx) a b ne (HM.mp u) (HM.mp v)
  have t:=field E k x (fun y j=>same _ _ _) od
  have pt(j:Axis)(h:j∈H k):
     value E k x j+fee E k x j≤3+3*(E x j).toNat+(5-atV E (step x j)):=by
    have n:=HM.mp h
    have a:=missing E k (step x j)
    have b:=HV E k (step x j)
    have c:atV E (step x j)≤6:=ceiling _ (small _ _ hx)
    unfold value fee fold
    simp only [if_neg n]
    cases e:E x j <;> cases s:E x k <;> cases f:E (step x j) k <;>simp [f]at b ⊢ <;>omega
  have q:=totalLe (H k) _ _ pt
  simp only [add,scale,const,HL,t]at q
  have v:total (H k) (fun j=>5-atV E (step x j))=deficit E k x:=by
    unfold H deficit
    rw [filtered]
    apply totalCong;intro i _;by_cases h:i=k <;>simp [h]
  rw [v]at q
  change 28+total (H k) (fee E k x)≤7*3+3*degH E k x+deficit E k x at q
  change 7+total (H k) (fee E k x)≤3*degH E k x+deficit E k x
  omega
theorem impossible (r:Graph)(k:Axis)(o:oddShores r k)(x:Nat)(hx:x∈V)
    (center:atV (on r) x=2)(lo:4≤atV (fold (on r) k) x)(hi:atV (fold (on r) k) x≤7)
    (ceiling:∀y∈V,atV (on r) y≤6)(sum:deficit (on r) k x≤4):False:=by
  have v:=bound r k o x hx ceiling
  have a:=HV (on r) k x
  have b:=HV (fold (on r) k) k x
  have c:=missing (fold (on r) k) k x
  rw [show fold (on r) k x k=on r x k by simp [fold]]at b
  cases eq:on r x k
  · have h:total (H k) (fee (on r) k x)=degH (fold (on r) k) k x:=by
      apply totalCong;intro j _;simp [fee,eq]
    simp only [eq,Bool.toNat_false]at a b
    omega
  · have h:total (H k) (fee (on r) k x)=lack (fold (on r) k) k x:=by
      apply totalCong;intro j _;simp [fee,eq]
    simp only [eq,Bool.toNat_true]at a b
    omega
#print axioms bound
#print axioms impossible
end Center91
