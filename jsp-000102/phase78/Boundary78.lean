import Orbit78
import Price78
namespace Boundary78
open Core75 Degree75 Shared78 Orbit78
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
def ct (l:List Axis)(f:Nat→Bool):=walk l (fun y=>(f y).toNat)
def rate (l:List Axis)(f:Nat→Bool)(y:Nat):=total l (fun i=>(slope f y i).toNat)
def bd (l:List Axis)(f:Nat→Bool):=walk l (rate l f)
theorem size (l:List Axis)(f:Nat→Bool)(x:Nat):ct l f x≤2^l.length:=by
  have j:=mono l _ (fun _=>1) (fun y=>show (f y).toNat≤1 by cases f y <;>decide) x
  rw [Orbit78.uniform,Nat.mul_one] at j
  exact j
theorem gap (l:List Axis)(f:Nat→Bool)(i:Axis)(x:Nat):
    ct l f x≤ct l f (step x i)+walk l (fun y=>(slope f y i).toNat) x:=by
  have h(y:Nat):(f y).toNat≤(f (step y i)).toNat+(slope f y i).toNat:=by
    unfold slope;cases f y <;>cases f (step y i) <;>decide
  have t:=mono l _ _ h x
  rw [mix,shift l (fun y=>(f y).toNat)] at t
  exact t
theorem symmetric (l:List Axis)(f:Nat→Bool)(i:Axis)(x:Nat):
    walk l (fun y=>(slope f y i).toNat) (step x i)=walk l (fun y=>(slope f y i).toNat) x:=by
  rw [←shift]
  simp only [slope,twice,Bool.xor_comm]
theorem lower (l:List Axis)(f:Nat→Bool)(n:l.length≤6)(x:Nat):
    2*Price78.p l.length (ct l f x)≤bd l f x:=by
  induction l generalizing x with
  | nil=>cases t:f x <;>simp [bd,ct,walk,t,Price78.p,Price78.table]
  | cons a l ih=>
    rw [List.length_cons] at n
    have h:=ih (by omega) x
    have j:=ih (by omega) (step x a)
    have z:=gap l f a x
    have b:=gap l f a (step x a)
    rw [twice,symmetric] at b
    let e:=fun y=>(slope f y a).toNat
    have eq:rate (a::l) f=(fun y=>e y+rate l f y):=rfl
    have s:bd (a::l) f x=bd l f x+bd l f (step x a)+2*walk l e x:=by
      unfold bd;rw [walk,eq,mix,mix]
      have v:walk l e (step x a)=walk l e x:=symmetric _ _ _ _
      omega
    have p:=Price78.recurrence l.length (ct l f x) (ct l f (step x a)) (by omega) (size _ _ _) (size _ _ _)
    rw [s,List.length_cons]
    change 2*Price78.p (l.length+1) (ct l f x+ct l f (step x a))≤_
    unfold e
    omega

theorem double (l:List Axis)(f:Nat→Bool):total V (rate l f)=2*part l (slope f):=by
  unfold rate part
  rw [swapTotals,←scale]
  apply totalCong;intro i _
  unfold Edge76.lower;rw [filtered]
  let p:=fun x=>if !x.testBit i.val then (slope f x i).toNat else 0
  have q(x:Nat):(slope f x i).toNat=p x+p (step x i):=by
    unfold p
    rw [Edge76.bit]
    cases x.testBit i.val <;>simp [slope,twice,Bool.xor_comm]
  rw [totalCong _ _ _ (fun x _=>q x),add,repeatSum]
  change _=2*total V p
  omega
#print axioms lower
end Boundary78
