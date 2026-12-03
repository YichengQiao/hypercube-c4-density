import Core75
namespace OneSeven81
open Core75

/-- Slot labels are the two horizontal words and the singleton projected cut.
    The rows may be any common physical ordering of the seven-cube edges. -/
def weight (es : List Nat) (f : Nat → Bool) := total es (fun e => (f e).toNat)
def mix (b r : Nat → Bool) := fun e => b e ^^ r e
def meet (b r : Nat → Bool) := fun e => b e && r e
def outside (a h : Nat → Bool) := fun e => a e && !(h e)

theorem cancellation (es : List Nat) (a b : Nat → Bool) :
    weight es (mix a b) + 2 * weight es (meet a b) = weight es a + weight es b := by
  unfold weight
  rw [←scale,←add,←add]
  apply totalCong
  intro e _
  unfold mix meet
  cases a e <;> cases b e <;> rfl

theorem excess (es : List Nat) (a h : Nat → Bool) :
    weight es (mix a h) + weight es a = weight es h + 2 * weight es (outside a h) := by
  unfold weight
  rw [←scale,←add,←add]
  apply totalCong
  intro e _
  unfold mix outside
  cases a e <;> cases h e <;> rfl

theorem budget (es : List Nat) (a b r : Nat → Bool)
    (count : weight es a + weight es b = 14)
    (star : weight es r = 7) (cross : weight es (mix a (mix b r)) = 7)
    (atMost : weight es (meet b r) ≤ 2) (smaller : weight es a ≤ weight es b) :
    let k := weight es (outside a (mix b r))
    5 ≤ weight es a ∧ weight es b ≤ 9 ∧ k + 7 = weight es a + weight es (meet b r)
      ∧ k ≤ 2 ∧ (k = 2 → weight es a = 7 ∧ weight es (meet b r) = 2) := by
  have t := cancellation es b r
  have u := excess es a (mix b r)
  dsimp only
  omega

#print axioms budget
end OneSeven81
