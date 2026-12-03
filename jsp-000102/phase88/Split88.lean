import Atlas88
import Pair87
namespace Split88
open Core75 Facet86 Atlas88
set_option maxHeartbeats 1000000
theorem triple (b c d:Nat)(p:41≤b)(q:b≤c)(r:c≤d)(s:d≤44)(u:b+c+d=127):
 (b=41 ∧ c=42 ∧ d=44)∨(b=41 ∧ c=43 ∧ d=43)∨(b=42 ∧ c=42 ∧ d=43):=by omega
theorem two (G:Graph)(f:free G)(v:joins G=85)(a b c d:Nat)
 (n:size G=counts a b c d)(w:40≤a)(p:a≤b)(q:b≤c)(r:c≤d)(s:d≤44)(u:a+b+c+d=168)
 (old:a=40→b=42 ∧ c=42 ∧ d=44)
 (fifth:size G≠counts 41 41 43 43)
 (cover:∀t,profile t G→atlas t G)(test:∀t,tests t):
 (a=40 ∧ b=42 ∧ c=42 ∧ d=44)∨(a=42 ∧ b=42 ∧ c=42 ∧ d=42):=by
  by_cases z:a=40
  · exact Or.inl ⟨z,old z⟩
  by_cases y:a=41
  · rcases triple b c d (by omega) q r s (by omega) with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩
    · rw [y,i,j,k]at n
      exact False.elim (Atlas88.forbidden false G f (cover false) (test false) ⟨n,v⟩)
    · rw [y,i,j,k]at n
      exact False.elim (fifth n)
    rw [y,i,j,k]at n
    exact False.elim (Atlas88.forbidden true G f (cover true) (test true) ⟨n,v⟩)
  omega
#print axioms triple
#print axioms two
end Split88
