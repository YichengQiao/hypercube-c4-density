import Inside79
namespace Boundary80
open Core75 Degree75 Shared78 Orbit78 Boundary78
set_option maxRecDepth 18500
set_option maxHeartbeats 8000000
def p (u:Nat) := ([0,7,12,17,20,25,28,31,32,37,40,43,44,47,48,49,48,53,56,59,60,63,64,65,64,67,68,69,68,69,68,67,64,69,72,75,76,79,80,81,80,83,84,85,84,85,84,83,80,83,84,85,84,85,84,83,80,81,80,79,76,75,72,69,64,69,72,75,76,79,80,81,80,83,84,85,84,85,84,83,80,83,84,85,84,85,84,83,80,81,80,79,76,75,72,69,64,67,68,69,68,69,68,67,64,65,64,63,60,59,56,53,48,49,48,47,44,43,40,37,32,31,28,25,20,17,12,7,0] : List Nat)[u]?.getD 0
theorem recurrence (a b:Nat)(va:a≤64)(vb:b≤64):
    p (a+b)≤Price78.p 6 a+Price78.p 6 b+(a-b)+(b-a):=by
  have test:∀x y:Fin 65,p (x.val+y.val)≤Price78.p 6 x.val+Price78.p 6 y.val+
    (x.val-y.val)+(y.val-x.val):=by decide +kernel
  exact test ⟨a,by omega⟩ ⟨b,by omega⟩
theorem lower7 (l:List Axis)(f:Nat→Bool)(n:l.length=7)(x:Nat):
    2*p (ct l f x)≤bd l f x:=by
  cases l with
  | nil=>simp at n
  | cons a l=>
    have len:l.length=6:=by simp only [List.length_cons]at n;omega
    have h:=lower l f (by omega) x
    have j:=lower l f (by omega) (step x a)
    have z:=Boundary78.gap l f a x
    have b:=Boundary78.gap l f a (step x a)
    rw [twice,symmetric] at b
    let e:=fun y=>(slope f y a).toNat
    have eq:rate (a::l) f=(fun y=>e y+rate l f y):=rfl
    have s:bd (a::l) f x=bd l f x+bd l f (step x a)+2*walk l e x:=by
      unfold bd;rw [walk,eq,mix,mix]
      have v:walk l e (step x a)=walk l e x:=symmetric _ _ _ _
      omega
    have v:=size l f x
    have w:=size l f (step x a)
    rw [len]at h j v w
    have pp:=recurrence _ _ v w
    rw [s]
    change 2*p (ct l f x+ct l f (step x a))≤_
    unfold e;omega
def select (l:List Axis)(f:Nat→Bool)(x:Nat):=if ct l f x≤64 then f x else !f x
theorem stable (l:List Axis)(f:Nat→Bool)(a:Axis)(h:a∈l)(x:Nat):
    slope f x a=slope (select l f) x a:=by
  have q:ct l f (step x a)=ct l f x:=invariant l _ x a h
  unfold slope select;rw [q]
  by_cases t:ct l f x≤64
  · simp [t]
  simp only [if_neg t]
  cases f x <;>cases f (step x a) <;>rfl
theorem counted (l:List Axis)(f:Nat→Bool)(n:l.length=7)(x:Nat):
    ct l (select l f) x=min (ct l f x) (128-ct l f x):=by
  have z(k:List Axis)(p:∀a∈k,a∈l)(y:Nat):ct k (select l f) y=
      if ct l f y≤64 then ct k f y else ct k (fun a=> !f a) y:=by
    induction k generalizing y with
    | nil=>
      change (select l f y).toNat=if ct l f y≤64 then (f y).toNat else (!f y).toNat
      unfold select;split <;>rfl
    | cons a k ih=>
      have h:ct l f (step y a)=ct l f y:=invariant l _ _ a (p _ (by simp))
      have w:=ih (fun b hb=>p b (List.mem_cons_of_mem _ hb))
      have r(f':Nat→Bool):ct (a::k) f' y=ct k f' y+ct k f' (step y a):=rfl
      simp only [r,w,h];split <;>rfl
  have j:ct l f x+ct l (fun a=> !f a) x=128:=by
    unfold ct;rw [←mix]
    have t(u:Nat):(f u).toNat+(!f u).toNat=1:=by cases f u <;>rfl
    simp only [t,Orbit78.uniform,n]
  rw [z l (fun _ h=>h) x]
  split <;>omega
theorem aggregate (l:List Axis)(nd:l.Nodup)(seven:l.length=7)(f:Nat→Bool)
    (a b:Nat)(c:∀u≤128,p u≤part l (slope f) → a*min u (128-u)≤b*p u):
    a*volume (select l f)≤b*part l (slope f):=by
  have bound(x:Nat)(hx:x∈V):2*(a*ct l (select l f) x)≤b*bd l f x:=by
    have z:=lower7 l f seven x
    have u:=limited l nd x hx (rate l f)
    rw [double] at u
    change bd l f x≤_ at u
    have s:=Boundary78.size l f x
    rw [seven]at s
    have q:=c (ct l f x) s (by omega)
    rw [←counted l f seven x] at q
    have e:=Nat.mul_le_mul_left b z
    rw [Nat.mul_left_comm b 2] at e
    omega
  have v:=totalLe V _ _ bound
  simp only [scale,ct,bd,times,seven,double] at v
  change 2*(a*(128*volume (select l f)))≤b*(128*(2*part l (slope f))) at v
  rw [Nat.mul_left_comm a 128, Nat.mul_left_comm b 128,Nat.mul_left_comm b 2] at v
  omega
theorem short (l:List Axis)(nd:l.Nodup)(seven:l.length=7)(f:Nat→Bool)
    (short:part l (slope f)≤29):
    14*volume (select l f)≤3*part l (slope f):=by
  have test:∀u:Fin 129,p u.val≤29→14*min u.val (128-u.val)≤3*p u.val:=by decide +kernel
  exact aggregate l nd seven f 14 3 (fun u v h=>test ⟨u,by omega⟩ (Nat.le_trans h short))
#print axioms short
end Boundary80
