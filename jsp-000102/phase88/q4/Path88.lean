import Price87

namespace Path88
open Price87 Rect85
set_option maxHeartbeats 350000

/-- The banned sites have a far copy and are forced on both outer joins
at saturation. A matching on the remaining sites defeats the link quota. -/
structure Blocked (x y : Chamber) where
  allSites : List Nat
  remaining : List Nat
  banned : List Nat
  cover : (banned ++ remaining).Perm allSites
  link : Nat → Bool
  far : Nat → Bool
  forbidden : ∀ p ∈ banned, far p = true ∧ force x p ∧ force y p
  clean : ∀ p ∈ banned, ¬ (far p = true ∧ x.keep p = true ∧
    y.keep p = true ∧ link p = true)
  matching : ProofOfLoss link remaining
  lo : Nat
  necessary : lo ≤ count link allSites
  expensive : remaining.length < lo + matching.pairs.length

private theorem drop (s : Nat → Bool) (l r : List Nat)
    (h : ∀ p ∈ l, s p = false) : count s (l ++ r) = count s r := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have z := h x (by simp)
    have a := ih (fun t ht => h t (by simp [ht]))
    simpa [count, z] using a

theorem obstruction {x y : Chamber} (b : Blocked x y)
    (fx : ∀ p, force x p → x.keep p = true)
    (fy : ∀ p, force y p → y.keep p = true) : False := by
  have ban : ∀ p ∈ b.banned, b.link p = false := by
    intro p hp
    obtain ⟨a,c,d⟩ := b.forbidden p hp
    cases e : b.link p
    · rfl
    · exact False.elim (b.clean p hp ⟨a,fx p c,fy p d,e⟩)
  have c := charge b.matching
  have l := b.necessary
  have h := b.expensive
  rw [← count_perm b.link b.cover, drop b.link _ _ ban] at l
  omega

/-- One obstruction at simultaneous neighbor minima buys one strict unit. -/
theorem strict (x y z d : Chamber) (l r : Nat)
    (j : 85 ≤ fourSum kept x y z d)
    (a : l ≤ loss y) (b : r ≤ loss z)
    (condition : loss y = l → loss z = r →
      Nonempty (Blocked x y) ∨ Nonempty (Blocked x z)) :
    loss d + loss x + l + r + 1 ≤ 43 := by
  obtain ⟨bound,sat⟩ := four x y z d j
  by_cases h : fourSum loss x y z d = 43 ∧ loss y = l ∧ loss z = r
  · obtain ⟨e,u,v⟩ := h
    have f := sat e
    rcases condition u v with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
    · exact False.elim (obstruction w (f x (by simp)) (f y (by simp)))
    · exact False.elim (obstruction w (f x (by simp)) (f z (by simp)))
  · unfold fourSum at bound h
    omega

/-- The sorted suffix includes its unfinished first midpoint. -/
theorem suffix (x y z d : Chamber) (p m l r : Nat)
    (j : 85 ≤ fourSum kept x y z d)
    (doneOrSorted : loss d ≤ p ∨ m ≤ loss x)
    (a : l ≤ loss y) (b : r ≤ loss z) :
    loss d ≤ max p (43 - m - l - r) := by
  have bnd := (four x y z d j).1
  unfold fourSum at bnd
  omega

#print axioms obstruction
#print axioms strict
#print axioms suffix
end Path88
