import Columns79
namespace Square79
open Core75 Bound75 Inside79 Shared78 Charge79
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
def arm (m:Mark)(a:Axis):=total V (twiceIn m a)
def side (m:Mark)(a:Axis)(v:Bool):Mark:=fun x=>m x && (x.testBit a.val == v)
theorem halves (m:Mark)(a:Axis):volume (side m a true)+volume (side m a false)=volume m:=by
  unfold volume;rw [←add]
  apply totalCong;intro x _
  unfold side;cases m x <;>cases x.testBit a.val <;>decide
theorem cross (m:Mark)(a:Axis)(v:Bool):arm m a≤2*volume (side m a v):=by
  rw [←both _ a]
  apply totalLe; intro x _
  unfold twiceIn N side;rw [Edge76.bit]
  cases m x <;>cases m (step x a) <;>cases x.testBit a.val <;>cases v <;>decide
theorem addUp (m:Mark)(a:Axis):
    sum (twiceIn m)=sum (twiceIn (side m a true))+sum (twiceIn (side m a false))+arm m a:=by
  have q(d:Axis)(x:Nat):twiceIn m d x=twiceIn (side m a true) d x+twiceIn (side m a false) d x+
      (if d=a then twiceIn m d x else 0):=by
    unfold twiceIn side
    by_cases e:d=a
    · subst d;rw [if_pos rfl,Edge76.bit];cases m x <;>cases m (step x a) <;>cases x.testBit a.val <;>decide
    rw [if_neg e,Edge76.stay x d a e];cases m x <;>cases m (step x d) <;>cases x.testBit a.val <;>decide
  have e(d:Axis):arm m d=arm (side m a true) d+arm (side m a false) d+(if d=a then arm m d else 0):=by
    have k:=totalCong V _ _ (fun x _=>q d x)
    rw [add,add]at k;by_cases f:d=a <;>simpa [arm,f,const] using k
  have t:=totalCong axes _ _ (fun d _=>e d)
  rw [add,add,pick _ Sites75.nodup,if_pos (Sites75.member a)]at t
  exact t
theorem square (m:Mark)(four:volume m=4)(all:sum (twiceIn m)=8)(a:Axis)(pos:arm m a≠0):
    arm m a=4 ∧ ∀x∈V,m (step x a)=m x:=by
  have eq:=halves m a
  have b:=cross m a true
  have c:=cross m a false
  have t:=addUp m a
  have l:=totalI (side m a true) (by omega)
  have r:=totalI (side m a false) (by omega)
  have test:∀u v:Fin 5,u.val+v.val=4→0<u.val→0<v.val→Gauge78.E u.val+Gauge78.E v.val≤2:=by decide +kernel
  have z:Gauge78.E (volume (side m a true))+Gauge78.E (volume (side m a false))≤2:=
    by
      have a1:volume (side m a true)<5:=by omega
      have a2:volume (side m a false)<5:=by omega
      have t1:volume (side m a true)>0:=by omega
      have t2:volume (side m a false)>0:=by omega
      exact test ⟨_,a1⟩ ⟨_,a2⟩ (eq.trans four) t1 t2
  have vz:arm m a=4:=by omega
  have pt(x:Nat):2*twiceIn m a x≤N m a x:=by
    unfold twiceIn N;cases m x <;>cases m (step x a) <;>decide
  have q:total V (N m a)≤total V (fun x=>2*twiceIn m a x):=by
    rw [both,scale];change 2*volume m≤2*arm m a;omega
  have sat:=Fine79.saturated V _ _ (fun x _=>pt x) q
  refine ⟨vz,?_⟩
  intro x hx
  have pp:=sat x hx
  unfold twiceIn N at pp
  cases h:m x <;>cases h':m (step x a) <;>simp [h,h'] at *
#print axioms square
end Square79
