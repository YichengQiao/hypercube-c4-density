import Arms83
namespace CopyThree84
open Arms83 Core75

def rows (l s R : Nat) : Prop :=
  (l = 8 ∧ s = 4 ∧ R = 20) ∨
  (l = 9 ∧ s = 3 ∧ (R = 17 ∨ R = 19 ∨ R = 21)) ∨
  (l = 10 ∧ s = 2 ∧ (R = 12 ∨ R = 14)) ∨
  (l = 10 ∧ s = 4 ∧ (R = 20 ∨ R = 22)) ∨
  (l = 11 ∧ s = 1 ∧ R = 7) ∨
  (l = 11 ∧ s = 3 ∧ (R = 17 ∨ R = 19)) ∨
  (l = 12 ∧ s = 0 ∧ R = 0) ∨
  (l = 12 ∧ s = 2 ∧ R = 12) ∨
  (l = 12 ∧ s = 4 ∧ (R = 20 ∨ R = 22 ∨ R = 24))

/-- Consequences of the edge-isoperimetric profile for a smaller Q7 shore. -/
def shore (s R : Nat) : Prop :=
  R ≤ 7*s ∧ (s = 1 → 7 ≤ R) ∧ (s = 2 → 12 ≤ R) ∧
  (s = 3 → 17 ≤ R) ∧ (s = 4 → 20 ≤ R) ∧
  (5 ≤ s → 25 ≤ R) ∧ R % 2 = s % 2

theorem nineRows (s R l m : Nat) (hs : shore s R)
    (h : l + R = 12 + 2*m) (minWord : l ≤ 12)
    (orig : 12 ≤ l+s) (inc : m ≤ l) (lim : m ≤ 3*s) :
    rows l s R ∧ (l = 8 → m = 8) := by
  unfold shore at hs
  obtain ⟨small,one,two,three,four,rest,p⟩ := hs
  have Z : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  unfold rows
  rcases Z with e | e | e | e | e <;> subst s <;> simp_all <;> omega

/-- Transport two minimal facet repairs by a shore boundary. The lower
    bounds are on the lengths of the two explicit full repairs. -/
theorem coverage (es : List Nat) (a b r : Nat → Bool) (s : Nat)
    (ha : size es a = 3) (hx : size es (toggled a (toggled b r)) = 9)
    (copyFloor : 15 ≤ size es a + size es (toggled b r))
    (origFloor : 15 ≤ size es a + size es b + s)
    (minimum : size es b ≤ size es (toggled b r))
    (hs : shore s (size es r))
    (lim : size es (within b r) ≤ 3*s) :
    size es (toggled b r) = 12 ∧
    size es (elsewhere a (toggled b r)) = 0 ∧
    rows (size es b) s (size es r) ∧
    (size es b = 8 → size es (within b r) = 8) := by
  have hit : size es (within b r) ≤ size es b := by
    unfold size
    apply totalLe
    intro x _
    unfold within
    cases b x <;> cases r x <;> decide
  have both : size es b + size es r =
      size es (toggled b r) + 2*size es (within b r) := by
    unfold size
    rw [←scale,←add,←add]
    apply totalCong
    intro x _
    unfold within toggled
    cases b x <;> cases r x <;> decide
  have t := partition es a b r
  refine ⟨by omega, by omega, ?_⟩
  exact nineRows s _ _ _ hs (by omega) (by omega) (by omega) hit lim
#print axioms coverage
end CopyThree84
