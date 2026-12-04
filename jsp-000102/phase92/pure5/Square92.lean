import Geometry76
import Matching91

namespace Square92
open Core75 Fold75 Degree75 Bound75 Repair75 Matching91
set_option maxHeartbeats 500000

theorem no (g r:Graph)(ok:free g)(k:Axis)(keep:agrees g r k)
    (odd:oddShores r k)(sub:subgraph r g){x z:Nat}{a b u v:Axis}
    (hx:x∈V)(hz:z∈V)(ne:x≠z)(ab:a≠b)
    (p:step x a=step z u)(q:step x b=step z v)
    (s:on (extras r g) x a=true)
    (t:on (extras r g) z u=true)(w:on (extras r g) z v=true):False:=by
  have au:a≠u:=by
    intro e
    have eq:step (step x a) u=step (step z u) u:=congrArg (fun y=>step y u) p
    rw [e,twice,twice]at eq
    exact ne eq
  have d:step (step x a) u=step (step x b) v:=by rw [p,q,twice,twice]
  obtain ⟨av,ub⟩:=Geometry76.diamond au ab d
  subst u;subst v
  have cut(y:Nat)(hy:y∈V)(i:Axis)(c:on (extras r g) y i=true):
      i≠k ∧ on g y i=true ∧ on r y i=false:=by
    have h:on g y i=true ∧ on r y i=false:=by simpa [Budget76.extra]using c
    refine ⟨?_,h⟩
    intro e;subst i;rw [keep y hy,h.1]at h;contradiction
  obtain ⟨ak,ga,ra⟩:=cut x hx a s
  obtain ⟨bk,gb,rb⟩:=cut z hz b t
  obtain ⟨_,gc,rc⟩:=cut z hz a w
  have rxb:on r x b=true:=by
    have f:=odd x (List.mem_range.mp hx) a b ab ak bk
    cases e:on r x b
    · simp [shape,p,q,same,ra,rb,rc,even,e]at f
    · rfl
  exact ok x (List.mem_range.mp hx) a b ab
    ⟨ga,sub x hx b rxb,by rw [p,same,gb],by rw [q,same,gc]⟩

#print axioms no
theorem three {x z:Nat}{a b c u v w:Axis}
    (ne:x≠z)(ab:a≠b)(ac:a≠c)(bc:b≠c)
    (p:step x a=step z u)(q:step x b=step z v)(t:step x c=step z w):False:=by
  have au:a≠u:=by
    intro e
    have eq:step (step x a) u=step (step z u) u:=congrArg (fun y=>step y u) p
    rw [e,twice,twice]at eq
    exact ne eq
  have d:step (step x a) u=step (step x b) v:=by rw [p,q,twice,twice]
  have f:step (step x a) u=step (step x c) w:=by rw [p,t,twice,twice]
  exact bc ((Geometry76.diamond au ab d).2.symm.trans (Geometry76.diamond au ac f).2)

#print axioms three
end Square92
