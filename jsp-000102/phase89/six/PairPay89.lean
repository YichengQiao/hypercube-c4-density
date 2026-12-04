import Std
namespace PairPay89
/-- A pair of distinct private blocker directions at one addition uses two
distinct deletions. Count pairs from the actual assigned blocker multiplicity. -/
def pairs (b : Nat) : Nat := b*(b-1)/2
theorem point (b : Nat) (h : b ≤ 7) : 2*b ≤ 3 + pairs b := by
  have k : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem total (s : List Nat) (ok : ∀ b ∈ s, b ≤ 7) :
    2*s.sum ≤ 3*s.length + (s.map pairs).sum := by
  induction s with
  | nil => simp
  | cons b s ih =>
    have a := point b (ok b (by simp))
    have t := ih (fun k hk => ok k (by simp [hk]))
    simp only [List.length_cons, List.sum_cons, List.map_cons]
    omega

theorem thresholds (b : List Nat) (n : b.length=9) (h : ∀ i ∈ b, i ≤ 7)
    (w u : Nat) (capacity : (b.map pairs).sum ≤ w) (small : 6*u ≤ 2*w) :
    (19 ≤ b.sum → 11 ≤ w ∧ 8 ≤ w-u) ∧
    (20 ≤ b.sum → 13 ≤ w ∧ 9 ≤ w-u) := by
  have := total b h
  omega
theorem triple (b : List Nat) (n : b.length=9) (h : ∀ i ∈ b, i ≤ 7)
    (w u : Nat) (capacity : (b.map pairs).sum ≤ w) (small : 6*u ≤ 2*w)
    (h18 : 18 ≤ b.sum) : 9 ≤ w ∧ 6 ≤ w-u := by
  have := total b h
  omega
#print axioms triple
#print axioms thresholds
end PairPay89
