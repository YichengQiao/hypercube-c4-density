import Inside79
namespace Charge79
open Core75 Fold75 Degree75 Shared78 Inside79
set_option maxRecDepth 5500
set_option maxHeartbeats 1250000
def exclusive (x y z:Bool):Prop := x.toNat+y.toNat+z.toNat≤1
instance(x y z:Bool):Decidable (exclusive x y z):=inferInstanceAs (Decidable (_≤1))
def unite (a b c:Mark):Mark:=fun x=>a x || b x || c x
def move (d a b:Bool):Nat:=(d ^^ (a ^^ b)).toNat
theorem edge : ∀x y z u v w a b c d:Bool,
    exclusive x y z → exclusive u v w → exclusive a b c →
    let l:=x || y || z
    let r:=u || v || w
    let n:=l.toNat+r.toNat
    let e:=(l && r).toNat
    let k:=if a || b || c then n else 0
    let X:=move d x u
    let Y:=move d y v
    let Z:=move d z w
    let h:=(if a then 0 else X)+(if b then 0 else Y)+(if c then 0 else Z)
    d.toNat+X+Y+Z+n ≤ 2*h+2*e+2*k ∧
    2*d.toNat+2*n ≤ 2*h+4*e+2*k:=by decide +kernel
def N (m:Mark)(a:Axis)(x:Nat):=(m x).toNat+(m (step x a)).toNat
def D (g r:Graph)(a:Axis)(x:Nat):=(diff g r x a).toNat
def K (m:Mark)(i j k a:Axis)(x:Nat):=if a=i ∨ a=j ∨ a=k then N m a x else 0
def sum (t:Axis→Nat→Nat):=total axes fun a=>total V (t a)
theorem totalD (g r:Graph):sum (D g r)=2*distance g r:=by
  rw [←distEq];unfold sum part
  rw [←scale];apply totalCong;intro a _
  unfold Edge76.lower;rw [filtered]
  exact PairBase78.double (D g r a) a (by intro x;simp [D,diff,same])
theorem totalI (m:Mark)(h:volume m≤32):sum (twiceIn m)≤2*Gauge78.E (volume m):=by
  unfold sum;rw [swapTotals];exact internal m h
theorem both (m:Mark)(a:Axis):total V (N m a)=2*volume m:=by
  unfold N;rw [add,repeatSum (fun x=>(m x).toNat) a]
  unfold volume;omega
theorem totalN (m:Mark):sum (N m)=16*volume m:=by
  unfold sum;simp only [both,const]
  change 8*(2*volume m)=_
  omega
theorem totalK (m:Mark)(i j k:Axis):sum (K m i j k)≤6*volume m:=by
  let t:=fun i a:Axis=> if a=i then 2*volume m else 0
  have one(b:Axis):total axes (t b)=2*volume m:=by
    unfold t;rw [pick _ Sites75.nodup,if_pos (Sites75.member b)]
  have bd(a:Axis):total V (K m i j k a)≤t i a+t j a+t k a:=by
    unfold K t
    by_cases h:a=i ∨ a=j ∨ a=k
    · simp only [if_pos h,both]
      rcases h with h|h|h <;>rw [if_pos h] <;> omega
    simp only [if_neg h,const,Nat.mul_zero,Nat.zero_le]
  have h:=totalLe axes _ _ (fun a _=>bd a)
  rw [add,add,one,one,one] at h
  unfold sum;omega
theorem le (f h:Axis→Nat→Nat)(ht:∀a x,x∈V→f a x≤h a x):sum f≤sum h:=
  totalLe _ _ _ (fun a _=>totalLe _ _ _ (ht a))
theorem plus (f h:Axis→Nat→Nat):sum (fun a x=>f a x+h a x)=sum f+sum h:=by
  simp only [sum,add]
theorem times (n:Nat)(f:Axis→Nat→Nat):sum (fun a x=>n*f a x)=n*sum f:=by
  simp only [sum,scale]
#print axioms edge
end Charge79
