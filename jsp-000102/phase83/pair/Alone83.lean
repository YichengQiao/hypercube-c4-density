import Shared78
import Degree75
namespace Alone83
open Core75 Fold75 Shared78 Degree75
set_option maxHeartbeats 1000000

/-- No other edit on any square through this edge. -/
def separate (g H:Graph)(x:Nat)(a:Axis):=
  ∀b:Axis,a≠b→on g x b=on H x b ∧
    on g (step x a) b=on H (step x a) b ∧ on g (step x b) a=on H (step x b) a

theorem isolated (g H:Graph)(x:Nat)(a:Axis)(hx:x∈V)
    (odd:allOdd H)(safe:free g)(newEdge:on g x a=true)(old:on H x a=false)
    (alone:separate g H x a):
    let d:=deg H x
    let e:=deg H (step x a)
    d+e≤7 ∧ 4≤charge d+charge e ∧ (3≤charge d ∨ 3≤charge e) ∧
      1≤charge (d+1)+charge (e+1):=by
  have small:x<256:=by simpa [V] using hx
  have one (b:Axis):
      (on H x b).toNat+(on H (step x a) b).toNat≤if a=b then 0 else 1:=by
    by_cases h:a=b
    · subst b; simp [same,old]
    rw [if_neg h]
    obtain ⟨u,v,t⟩:=alone b h
    have f:=safe x small a b h
    rw [newEdge,u,v,t] at f
    have w:=odd x hx a b h
    unfold shape at w
    rw [old]at w
    have check:∀p q r:Bool, even (false,r,p,q)=false →
        ¬(true=true ∧ p=true ∧ q=true ∧ r=true) → p.toNat+q.toNat≤1:=by decide +kernel
    exact check _ _ _ w f
  have count:∀k:Axis,total axes (fun b=>if k=b then 0 else 1)=7:=by decide +kernel
  have h:=totalLe axes _ _ (fun b _=>one b)
  rw [add,count] at h
  change deg H x+deg H (step x a)≤7 at h
  have tab:∀d e:Fin 8,d.val+e.val≤7→
      4≤charge d.val+charge e.val ∧ (3≤charge d.val ∨ 3≤charge e.val) ∧
      1≤charge (d.val+1)+charge (e.val+1):=by decide +kernel
  exact ⟨h, tab ⟨deg H x,by omega⟩ ⟨deg H (step x a),by omega⟩ h⟩
#print axioms isolated
end Alone83
