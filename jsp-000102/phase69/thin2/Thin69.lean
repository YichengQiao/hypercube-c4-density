import Std

namespace Thin69

/-- The penalty at two sites joined by a common high edge, one of
    which is a hole of the saturated low prism. -/
theorem site_charge (h x y H X Y : Int)
    (a : h + H ≤ 1) (b : x + X ≤ 1) (c : y + Y ≤ 1) :
    1 ≤ (2-h-x-y) + (2-H-X-Y) := by omega

theorem double_charge (h cross : Nat) (first second rest : Int)
    (total : 64 - (h : Int) - (cross : Int) = first + second + rest)
    (x : 1 ≤ first) (y : 1 ≤ second) (z : 0 ≤ rest) :
    h + cross ≤ 62 := by omega

theorem diagonal_impossible (a b c p q : Nat)
    (sumH : a + b + c = 58) (diag : c ≤ 21)
    (pa : 44 ≤ p) (pb : 44 ≤ q) (ap : a + p ≤ 62) (bq : b + q ≤ 62) :
    False := by omega

theorem adjacent_requires_twenty (a b c p q : Nat)
    (sumH : a + b + c = 58) (diag : c ≤ 20)
    (pa : 45 ≤ p) (pb : 44 ≤ q) (bq : b + q ≤ 62) :
    20 ≤ a ∧ 65 ≤ a + p := by omega

theorem any_hit_impossible (a p : Nat) (first second rest : Int)
    (need : 65 ≤ a + p)
    (total : 64 - (a : Int) - (p : Int) = first + second + rest)
    (x : 1 ≤ first) (y : -1 ≤ second) (z : 0 ≤ rest) :
    False := by omega

def endpoints : List (Nat × Nat) → List Nat
  | [] => []
  | p :: ps => p.1 :: p.2 :: endpoints ps

def count (s : Nat → Bool) (v : List Nat) : Nat :=
  (v.map fun x => (s x).toNat).sum

theorem count_perm (s : Nat → Bool) {u v : List Nat} (h : u.Perm v) :
    count s u = count s v := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [count] at *; omega
  | swap x y l => simp [count]; omega
  | trans h k ih ik => exact ih.trans ik

theorem count_le (s : Nat → Bool) (u : List Nat) : count s u ≤ u.length := by
  induction u with
  | nil => simp [count]
  | cons x u ih => cases h : s x <;> simp [count, h] at * <;> omega

theorem match_charge (s : Nat → Bool) (ps : List (Nat × Nat)) (rest : List Nat)
    (indep : ∀ p ∈ ps, ¬ (s p.1 = true ∧ s p.2 = true)) :
    count s (endpoints ps ++ rest) ≤ ps.length + rest.length := by
  induction ps with
  | nil => simpa [endpoints] using count_le s rest
  | cons p ps ih =>
    have here := indep p (by simp)
    have bound := ih (fun q h => indep q (by simp [h]))
    cases h : s p.1 <;> cases k : s p.2 <;>
      simp [endpoints, count, h, k] at * <;> omega

/-- Physical matching certificates can supply the partition by appending
    the six vertices not incident to any of their thirteen edges. -/
theorem matching13 (s : Nat → Bool) (ps : List (Nat × Nat)) (rest : List Nat)
    (num : ps.length = 13) (left : rest.length = 6)
    (partition : (endpoints ps ++ rest).Perm (List.range 32))
    (indep : ∀ p ∈ ps, ¬ (s p.1 = true ∧ s p.2 = true)) :
    count s (List.range 32) ≤ 19 := by
  rw [← count_perm s partition]
  have bound := match_charge s ps rest indep
  omega

#print axioms matching13
#print axioms diagonal_impossible
#print axioms adjacent_requires_twenty
#print axioms any_hit_impossible
end Thin69

