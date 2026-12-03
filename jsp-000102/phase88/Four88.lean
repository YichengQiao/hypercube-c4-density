import Budget88
namespace Four88
open Ring88 Core75 Budget88
set_option maxHeartbeats 1400000
def used (m:Board)(j:J):=total ts (mark m j)
theorem radial (m:Board)(inside outside degree:J→Nat)(missing spare:Nat)
  (needDeg:40≤total rows degree+missing)(limit:missing≤2)
  (arms:∀j,degree j=2+inside j+outside j)
  (inner:total rows inside≤12)(inc:∀j,outside j≤3+used m j)
  (avail:total rows (used m)+spare≤6):
  total rows (used m)=6 ∧ spare=0 ∧ missing=2 ∧ total rows degree=38:=by
  have h:=totalLe rows _ _ (fun j _=>inc j)
  have k:=totalCong rows _ _ (fun j _=>arms j)
  simp only [add,Core75.const]at h k
  have b:rows.length=4:=rfl
  omega
theorem pin (xs:List α)(f g:α→Nat)(h:∀x∈xs,f x≤g x)
  (s:total xs f=total xs g):∀x∈xs,g x≤f x:=by
  induction xs with
  | nil=>simp
  | cons x l ih=>
    have q:=h x (by simp)
    have a:∀i∈l,f i≤g i:=fun i t=>h i (by simp [t])
    have j:=totalLe _ _ _ a
    change f x+total l f=g x+total l g at s
    have r:=ih a (by omega)
    intro y e
    rcases List.mem_cons.mp e with e|e
    · subst y;omega
    exact r _ e
theorem support (m:Board)(inside outside degree:J→Nat)(b:Bool)
  (mass:total rows (used m)=6)
  (arms:∀j,degree j=2+inside j+outside j)
  (small:∀j,inside j≤3)(inc:∀j,outside j≤3+used m j)
  (lower:∀j,8+stock b j≤degree j):bounded m b:=by
  have w(j:J):stock b j≤used m j:=by
    have s:=small j
    have p:=inc j
    have a:=arms j
    have l:=lower j
    omega
  have h:=pin rows _ _ (fun j _=>w j) ((stockSum b).trans mass.symm)
  have allJ:∀j:J,j∈rows:=by decide +kernel
  exact fun j=>h j (allJ j)
theorem exclusion (m:Board)(inside outside degree:J→Nat)(missing spare:Nat)
  (needDeg:40≤total rows degree+missing)(limit:missing≤2)
  (arms:∀j,degree j=2+inside j+outside j)
  (inner:total rows inside≤12)(inc:∀j,outside j≤3+used m j)
  (avail:total rows (used m)+spare≤6)
  (small:spare=0→∀j,inside j≤3)
  (extra:spare=0→missing=2→∃b, (∀j,8+stock b j≤degree j) ∧
      ∃es:List Nat,es.Nodup ∧ 4≤es.length ∧ ∀e∈es,eligible m b e):False:=by
  obtain ⟨a,z,d,_⟩:=radial m inside outside degree missing spare needDeg limit arms inner inc avail
  obtain ⟨b,lo,es,p,t,w⟩:=extra z d
  have u:=support m inside outside degree b a arms (small z) inc lo
  have k:=Budget88.sufficient m b u es p w
  omega
#print axioms radial
#print axioms support
#print axioms exclusion
end Four88
