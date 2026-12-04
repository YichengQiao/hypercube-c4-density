import Arms83
namespace Arms92
open Core75 Arms83

/-- The slots are all projected edges. t counts links within S and br
    counts boundary edges in B. The bound on t follows from simplicity
    and bipartiteness for up to three sites. -/
theorem pack (es:List Nat)(a b r:Nat→Bool)(z t:Nat)
    (positive:z≥1) (total:size es a+size es b+z=17)
    (strictA:size es a≥7)(strictB:size es b≥7)
    (bd:size es r+2*t=7*z)(links:t+1≤z)
    (ba:size es (within a r)≤2*z)(bb:size es (within b r)≤2*z)
    (cross:size es (toggled a (toggled b r))=5):
    let n:=size es a
    let m:=size es b
    let br:=size es (within b r)
    let k:=size es (elsewhere a (toggled b r))
    z≤3 ∧ t+1=z ∧ k+6+3*z=n+t+br ∧ k≤3-z ∧
    (z=3→n=7 ∧ m=7 ∧ br=6) ∧
    (z=2→n=7→br=4 ∧ k=0) ∧
    (∀d:Nat,br≤d+2*(z-1)→9≤d+n):=by
  have swap:size es (toggled b (toggled a r))=5:=by
    rw [←cross]
    apply totalCong
    intro x _
    unfold toggled
    cases a x <;>cases b x <;>cases r x <;>rfl
  have u:=partition es a b r
  have v:=partition es b a r
  dsimp only
  have lim:z≤3:=by omega
  have con:t+1=z:=by omega
  refine ⟨lim,con,by omega,by omega,by omega,by omega,?_⟩
  intro d h
  omega
#print axioms pack
end Arms92
