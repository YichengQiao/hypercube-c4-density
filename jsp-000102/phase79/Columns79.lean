import Rigidity79
import Profile78
namespace Columns79
open Core75 Bound75 Shared78 PairBase78 Slot79
set_option maxRecDepth 4800
set_option maxHeartbeats 900000
def colCost (g h:Graph)(i:Axis):=BaseTri78.single (diff g h) i
theorem price (g h:Graph)(i:Axis):edits g h i=2*colCost g h i:=by
  unfold edits colCost BaseTri78.single Edge76.lower
  rw [filtered]
  exact double (Charge79.D g h i) i (by intro x;simp [Charge79.D,diff,same])
theorem parity (g h:Graph)(i:Axis):(colCost g h i+col g i)%2=col h i%2:=by
  have t:∀p q:Bool,(p^^q).toNat+p.toNat=q.toNat+2*(p && !q).toNat:=by decide +kernel
  have u:=totalCong (Edge76.lower i) _ _ (fun x _=>t (on g x i) (on h x i))
  rw [add,add,scale]at u
  change colCost g h i+col g i=col h i+2*_ at u
  omega
theorem allParity (H:Graph)(o:allOdd H)(i j:Axis):col H i%2=col H j%2:=by
  by_cases h:i=j
  · simp [h]
  exact commonParity H i j h (fun x hx=>o x hx _ _ h)
theorem tally (l:List Axis)(len:l.length=5)(nd:l.Nodup)(g H:Graph)
    (o:allOdd H)(h:Axis)(mem:h∈l)(A:isA g h)(n:Nat)
    (shapes:n=0 ∨ n=4 ∨ n=5)(ed:total l (edits g H)=2*n):
    (n=4 ∧ col H h%2=0 ∧ ∀a∈l,colCost g H a=if a=h then 0 else 1) ∨
    (n=5 ∧ col H h%2=1):=by
  have n0:total l (colCost g H)=n:=by
    rw [totalCong _ _ _ (fun i _=>price g H i),scale] at ed
    omega
  let base:=fun a:Axis=>if a=h then col H h%2 else 1-col H h%2
  let over:=fun a:Axis=>colCost g H a/2
  have pt(a:Axis):colCost g H a=base a+2*over a:=by
    have v:=parity g H a
    have u:=allParity H o a h
    unfold base over;by_cases e:a=h
    · subst a;rw [A.1]at v;rw [if_pos rfl];omega
    rw [A.2 a e] at v;rw [if_neg e];omega
  have total0:total l base=(if col H h%2=0 then 4 else 1):=by
    have u:total l (fun a=>if a=h then 1 else 0)=1:=by rw [pick _ nd,if_pos mem]
    by_cases even0:col H h%2=0
    · have z(a:Axis):base a+(if a=h then 1 else 0)=1:=by unfold base;split <;>omega
      have eq:=totalCong l _ _ (fun a _=>z a)
      rw [add,const,len,u] at eq
      rw [if_pos even0];omega
    have z(a:Axis):base a=(if a=h then 1 else 0):=by unfold base;split <;>omega
    rw [if_neg even0,totalCong l _ _ (fun a _=>z a),u]
  have v:=totalCong l _ _ (fun a _=>pt a)
  rw [add,scale,n0] at v
  by_cases hz:col H h%2=0
  · rw [if_pos hz]at total0
    have nn:n=4:=by omega
    left;refine ⟨nn,hz,?_⟩
    have e:=Fine79.saturated l base (colCost g H) (fun a _=>by have b:=pt a;omega) (by omega)
    intro a ha;rw [←e a ha];simp [base,hz]
  rw [if_neg hz]at total0
  right;omega
#print axioms tally
end Columns79
