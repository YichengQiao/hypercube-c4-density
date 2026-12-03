import Std
namespace Minima83

def low {α : Type} (v : α → Nat) (xs : List α) : List α :=
  xs.filter (fun i => v i == 13)

theorem total {α : Type} (v : α → Nat) (xs : List α)
    (h : ∀ i ∈ xs, 13 ≤ v i ∧ v i % 2 = 1) :
    15 * xs.length ≤ (xs.map v).sum + 2 * (low v xs).length := by
  induction xs with
  | nil => simp [low]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun i hi => h i (by simp [hi]))
    by_cases c : v x = 13
    · simp [low, c] at b ⊢
      omega
    · simp [low, c] at b ⊢
      omega

theorem five {α : Type} (v : α → Nat) (xs : List α)
    (hn : xs.Nodup) (h8 : xs.length = 8) (hs : (xs.map v).sum = 110)
    (h : ∀ i ∈ xs, 13 ≤ v i ∧ v i % 2 = 1) :
    ∃ ys : List α, ys.length = 5 ∧ ys.Nodup ∧ ∀ i ∈ ys, i ∈ xs ∧ v i = 13 := by
  have q := total v xs h
  have r : 5 ≤ (low v xs).length := by omega
  let L := (low v xs).take 5
  refine ⟨L, ?_, ?_, ?_⟩
  · simp [L, Nat.min_eq_left r]
  · exact (List.take_sublist 5 _).nodup ((List.filter_sublist).nodup hn)
  · intro i hi
    have e : i ∈ low v xs := (List.take_sublist 5 _).subset hi
    simpa [low] using e

#print axioms five
end Minima83
