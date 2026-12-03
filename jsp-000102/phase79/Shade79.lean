import Square79
namespace Shade79
open Core75 Bound75 Shared78 Charge79 Inside79 Square79
set_option maxRecDepth 5000
set_option maxHeartbeats 700000
theorem still (u:Mark)(even0:volume u%2=0)(a:Axis)(short:total V (fun x=>(slope u x a).toNat)≤2):
    ∀x∈V,slope u x a=false:=by
  have v(x:Nat):(slope u x a).toNat+2*twiceIn u a x=N u a x:=by
    unfold slope twiceIn N;cases u x <;>cases u (step x a) <;>decide
  have z:=totalCong V _ _ (fun x _=>v x)
  rw [add,scale,both] at z
  have e:=PairBase78.double (twiceIn u a) a (by intro x;simp [twiceIn,twice,Bool.and_comm])
  intro x hx
  have b:=Sites75.one V List.nodup_range x hx (fun x=>(slope u x a).toNat)
  have no:(slope u x a).toNat=0:=by omega
  cases h:slope u x a <;>simp [h] at *
theorem armLight (m:Mark)(h:Axis)(four:volume m=4)(all:sum (twiceIn m)=8):
    ∃a,a≠h ∧ arm m a≠0:=by
  apply Classical.byContradiction;intro fail
  have test(a:Axis):arm m a≤if a=h then 4 else 0:=by
    by_cases z:arm m a=0
    · simp [z]
    have e:¬a≠h:=fun u=>fail ⟨a,u,z⟩
    have y: a=h:=Classical.byContradiction e
    rw [if_pos y,(square m four all a z).1];decide
  have v:=totalLe axes _ _ (fun a _=>test a)
  rw [pick _ Sites75.nodup,if_pos (Sites75.member h)]at v
  change sum (twiceIn m)≤4 at v
  omega
theorem none (m:Mark)(a:Axis)(never:∀x∈V,N m a x≤1):arm m a=0:=by
  have t(x:Nat)(hx:x∈V):twiceIn m a x=0:=by
    have b:=never x hx
    unfold N at b;unfold twiceIn
    cases h:m x <;>cases u:m (step x a) <;>simp [h,u] at *
  unfold arm;rw [totalCong _ _ _ t,const,Nat.mul_zero]
theorem oddColor (g H:Graph)(a:Axis)(p q w:Mark)
    (cost:Slot79.edits g H a=2)
    (same:∀x∈V,unite p q w (step x a)=unite p q w x)
    (rule:∀x∈V, (N (unite p q w) a x=0 → diff g H x a=false) ∧
       (N (unite p q w) a x=2 → diff g H x a=(slope p x a||slope q x a||slope w x a))):
    volume p%2=1 ∨ volume q%2=1 ∨ volume w%2=1:=by
  have key(x:Nat)(hx:x∈V):diff g H x a=(slope p x a||slope q x a||slope w x a):=by
    cases e:unite p q w x
    · have f:unite p q w (step x a)=false:=(same x hx).trans e
      rw [(rule x hx).1 (by simp [N,e,f])]
      simp [unite] at e f
      simp [slope,e,f]
    exact (rule x hx).2 (by simp [N,same x hx,e])
  apply Classical.byContradiction;intro n
  have no(u:Mark)(even0:volume u%2=0)(le:∀x∈V,(slope u x a).toNat≤D g H a x):
      ∀x∈V,slope u x a=false:=by
    have z:=totalLe V _ _ le
    change _ ≤ Slot79.edits g H a at z
    exact still u even0 a (by omega)
  have test:∀a b c:Bool,a.toNat≤(a||b||c).toNat ∧ b.toNat≤(a||b||c).toNat ∧
      c.toNat≤(a||b||c).toNat:=by decide +kernel
  have u:=no p (by omega) (by intro x hx;rw [D,key x hx];exact (test _ _ _).1)
  have v:=no q (by omega) (by intro x hx;rw [D,key x hx];exact (test _ _ _).2.1)
  have z:=no w (by omega) (by intro x hx;rw [D,key x hx];exact (test _ _ _).2.2)
  have b(x:Nat)(hx:x∈V):D g H a x=0:=by simp [D,key x hx,u x hx,v x hx,z x hx]
  unfold Slot79.edits at cost
  rw [totalCong V _ _ b,const]at cost
  omega
#print axioms oddColor
end Shade79
