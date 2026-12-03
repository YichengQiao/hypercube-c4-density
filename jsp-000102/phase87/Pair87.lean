import Atlas87
namespace Pair87
open Core75 Facet86 Views87
def counts (a b c:Nat)(i:Fin 7):Nat:=
  ([38,40,40,a,b,c,51]:List Nat)[i.val]!
theorem partition (a b c:Nat)(p:40≤a)(q:a≤b)(r:b≤c)(u:c≤44)(h:a+b+c=128):
 (a=40 ∧ b=44 ∧ c=44) ∨ (a=41 ∧ b=43 ∧ c=44) ∨
 (a=42 ∧ b=42 ∧ c=44) ∨ (a=42 ∧ b=43 ∧ c=43):=by omega
theorem survivor (G:Graph)(f:free G)(v:joins G=85)(a b c:Nat)
  (n:size G=counts a b c)(p:40≤a)(q:a≤b)(r:b≤c)(u:c≤44)(h:a+b+c=128)
  (zero:size G≠counts 40 44 44)
  (cover:∀t,matched t G→Atlas87.atlas t G)
  (verified:∀t,Atlas87.tests t):a=42 ∧ b=42 ∧ c=44:=by
  obtain z|z|z|z:=partition a b c p q r u h
  · rw [z.1,z.2.1,z.2.2]at n
    exact False.elim (zero n)
  · rw [z.1,z.2.1,z.2.2]at n
    exact False.elim (Atlas87.forbidden false G f (cover false) (verified false) ⟨n,v⟩)
  · exact z
  rw [z.1,z.2.1,z.2.2]at n
  exact False.elim (Atlas87.forbidden true G f (cover true) (verified true) ⟨n,v⟩)
#print axioms partition
#print axioms survivor
end Pair87
