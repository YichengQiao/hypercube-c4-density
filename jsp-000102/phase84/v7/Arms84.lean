import Arms83
namespace Arms84
open Core75 Arms83

/-- The cube is bipartite: four vertices span at most four links and
five span at most six. Keep these and the boundary count explicit. -/
theorem pack (es:List Nat)(a b r:Nat→Bool)(z t:Nat)
    (pos:z≥1) (total:size es a+size es b+z=15)
    (small:size es a≥5)(order:size es a≤size es b)
    (bd:size es r+2*t=7*z)
    (smallLinks:z≤3 → t+1≤z)(four:z=4 → t≤4)(five:z=5 → t≤6)
    (ba:size es (within a r)≤2*z)(bb:size es (within b r)≤2*z)
    (cross:size es (toggled a (toggled b r))=7):
    let n:=size es a
    let m:=size es b
    let br:=size es (within b r)
    let k:=size es (elsewhere a (toggled b r))
    z≤3 ∧ n≤7 ∧ k+4+3*z=n+t+br ∧ k≤n-5 ∧ 4+z≤m+t ∧
      (∀d:Nat,br≤d+2*(z-1) → 7≤d+n):=by
  have tri:size es r≤size es a+size es b+size es (toggled a (toggled b r)):=by
    unfold size
    rw [←add,←add]
    apply totalLe
    intro e _
    unfold toggled
    cases a e <;>cases b e <;>cases r e <;>decide
  have le:z≤3:=by omega
  have links:=smallLinks le
  have swap:size es (toggled b (toggled a r))=7:=by
    rw [←cross]
    apply totalCong
    intro x _
    unfold toggled
    cases a x <;>cases b x <;>cases r x <;>rfl
  have u:=partition es a b r
  have v:=partition es b a r
  dsimp only
  refine ⟨le,by omega,by omega,by omega,by omega,?_⟩
  intro d h
  omega
#print axioms pack
end Arms84
