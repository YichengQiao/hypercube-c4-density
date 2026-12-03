import Std
namespace Arm75

structure Arm where
  x : Bool
  b : Bool
  c : Bool
  u : Bool
  v : Bool

def allowed (bit : Bool) (a : Arm) : Prop :=
  (a.u = true → a.x ≠ a.b) ∧
  (a.u = true → a.v = true → xor (xor a.b a.c) bit = false)

def val (b : Bool) : Nat := if b then 1 else 0

def positive (bit : Bool) (a : Arm) : Nat :=
  val a.c + val (xor (!a.x) (!a.v)) + val (xor a.c (!a.v)) +
    if bit then val a.b + val (xor a.x a.u) else 0

def negative (bit : Bool) (a : Arm) : Nat :=
  if bit then val (xor a.b a.u) else val (!a.x)

theorem one (bit : Bool) (a : Arm) :
    allowed bit a → positive bit a ≤ negative bit a + 2 + val bit := by
  cases a with | mk x b c u v =>
    cases bit <;> cases x <;> cases b <;> cases c <;> cases u <;> cases v <;>
      unfold allowed positive negative val <;> decide

theorem many (bit : Bool) (l : List Arm) (hl : ∀ a ∈ l, allowed bit a) :
    (l.map (positive bit)).sum ≤ (l.map (negative bit)).sum + l.length * (2 + val bit) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have good := one bit a (hl a (by simp))
    have sub := ih (fun b h => hl b (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem impossible (bit : Bool) (l : List Arm) (size : l.length = 5)
    (hl : ∀ a ∈ l, allowed bit a)
    (gain : (l.map (negative bit)).sum + 11 + 5*val bit ≤ (l.map (positive bit)).sum) :
    False := by
  have h := many bit l hl
  rw [size] at h
  omega
def upperOdd (a : Arm) := val a.c
def lowerFoldU (a : Arm) := val (xor (!a.x) (!a.v))
def upperFoldU (a : Arm) := val (xor a.c (!a.v))
def lowerFoldT (a : Arm) := val (xor a.x a.u)
def upperT (a : Arm) := val a.b
def total (l : List Arm) (f : Arm → Nat) := (l.map f).sum

theorem additivity (bit : Bool) (l : List Arm) :
    total l (positive bit) = total l upperOdd + total l lowerFoldU + total l upperFoldU +
      if bit then total l upperT + total l lowerFoldT else 0 := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    cases bit <;> simp [total,upperOdd,lowerFoldU,upperFoldU,upperT,lowerFoldT,positive] at * <;> omega

theorem impossible_of_counts (bit : Bool) (l : List Arm) (size : l.length = 5)
    (hl : ∀ a ∈ l, allowed bit a)
    (hU : 5 ≤ total l upperOdd + 2*val bit)
    (hf : 5 ≤ total l upperFoldU + 2*val bit)
    (hx : 4 ≤ total l lowerFoldU)
    (hp : 4 ≤ total l upperT)
    (hq : 4 ≤ total l lowerFoldT)
    (hm : total l (negative bit) + val bit ≤ 3) :
    False := by
  apply impossible bit l size hl
  change total l (negative bit) + 11 + 5*val bit ≤ total l (positive bit)
  rw [additivity]
  cases bit <;> simp only [val, Bool.false_eq_true, ↓reduceIte] at * <;> omega
end Arm75
#print axioms Arm75.impossible_of_counts
