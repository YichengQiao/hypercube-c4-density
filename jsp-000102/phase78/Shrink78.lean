import Boundary78
namespace Shrink78
open Core75 Degree75 Shared78 Orbit78 Boundary78
set_option maxHeartbeats 700000
set_option maxRecDepth 4200
def select (l:List Axis)(f:Nat→Bool)(x:Nat):=if ct l f x≤32 then f x else !f x
theorem stable (l:List Axis)(f:Nat→Bool)(a:Axis)(h:a∈l)(x:Nat):
    slope f x a=slope (select l f) x a:=by
  have q:ct l f (step x a)=ct l f x:=invariant l _ x a h
  unfold slope select;rw [q]
  by_cases t:ct l f x≤32
  · simp [t]
  simp only [if_neg t]
  cases f x <;>cases f (step x a) <;>rfl
theorem counted (l:List Axis)(f:Nat→Bool)(n:l.length=6)(x:Nat):
    ct l (select l f) x=min (ct l f x) (64-ct l f x):=by
  have z(k:List Axis)(p:∀a∈k,a∈l)(y:Nat):ct k (select l f) y=
      if ct l f y≤32 then ct k f y else ct k (fun a=> !f a) y:=by
    induction k generalizing y with
    | nil=>
      change (select l f y).toNat=if ct l f y≤32 then (f y).toNat else (!f y).toNat
      unfold select;split <;>rfl
    | cons a k ih=>
      have h:ct l f (step y a)=ct l f y:=invariant l _ _ a (p _ (by simp))
      have w:=ih (fun b hb=>p b (List.mem_cons_of_mem _ hb))
      have r(f':Nat→Bool):ct (a::k) f' y=ct k f' y+ct k f' (step y a):=rfl
      simp only [r,w,h];split <;>rfl
  have j:ct l f x+ct l (fun a=> !f a) x=64:=by
    unfold ct;rw [←mix]
    have t(u:Nat):(f u).toNat+(!f u).toNat=1:=by cases f u <;>rfl
    simp only [t,Orbit78.uniform,n]
  rw [z l (fun _ h=>h) x]
  split <;>omega
theorem aggregate (l:List Axis)(nd:l.Nodup)(six:l.length=6)(f:Nat→Bool)
    (a b:Nat)(c:∀u≤64,Price78.p 6 u≤part l (slope f) → a*min u (64-u)≤b*Price78.p 6 u):
    a*volume (select l f)≤b*part l (slope f):=by
  have bound(x:Nat)(hx:x∈V):2*(a*ct l (select l f) x)≤b*bd l f x:=by
    have z:=Boundary78.lower l f (by omega) x
    have u:=limited l nd x hx (rate l f)
    rw [double] at u
    change bd l f x≤_ at u
    rw [six] at z
    have s:=Boundary78.size l f x
    rw [six]at s
    have q:=c (ct l f x) s (by omega)
    rw [←counted l f six x] at q
    have e:=Nat.mul_le_mul_left b z
    rw [Nat.mul_left_comm b 2] at e
    omega
  have v:=totalLe V _ _ bound
  simp only [scale,ct,bd,times,six,double] at v
  change 2*(a*(64*volume (select l f)))≤b*(64*(2*part l (slope f))) at v
  rw [Nat.mul_left_comm a 64, Nat.mul_left_comm b 64,Nat.mul_left_comm b 2] at v
  omega
theorem general (i j:Axis)(ne:i≠j)(f:Nat→Bool)(q:part (common i j) (slope f)≤26):
    ∃ t,potential i j (slope f) t ∧ Glue77.profile (volume t)≤part (common i j) (slope f) ∧
      (volume t=0 ∨ 2*volume t+4≤part (common i j) (slope f)):=by
  let L:=common i j
  have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have n:L.length=6:=Common78.size i j ne
  refine ⟨select L f,fun x _ a p=>stable L f a p x,?_⟩
  change part L _ ≤26 at q
  change Glue77.profile (volume (select L f))≤part L _ ∧ (volume (select L f)=0 ∨ 2*volume (select L f)+4≤part L _)
  have b:=aggregate L nd n f
  by_cases sm:part L (slope f)≤14
  · have h:=b 14 3 (fun u v e=>(Price78.small u v (by omega)).1)
    by_cases m:part L (slope f)<6
    · have w:=b 1 0 (fun u v e=>by have t:=(Price78.small u v (by omega)).2;omega)
      have t:volume (select L f)=0:=by omega
      simp [t,Glue77.profile]
    unfold Glue77.profile;repeat' first | omega | split
  have h:=b 3 1 (fun u v e=>by have p:=Price78.medium u v (by omega);omega)
  unfold Glue77.profile;repeat' first | omega | split
theorem shrink:Shrink:=by
  intro i j ne f q
  obtain ⟨t,a,b,_⟩:=general i j ne f (by omega)
  exact ⟨t,a,b⟩
#print axioms shrink
end Shrink78
