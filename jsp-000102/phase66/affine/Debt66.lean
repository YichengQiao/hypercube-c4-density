import Std.Tactic

namespace Affine66

structure Cell where
  capacity : Nat
  actual : Nat
  charged : Nat
  missed : Bool
  deriving DecidableEq
def valid (c : Cell) : Prop :=
  c.actual ≤ c.capacity ∧ c.charged + (if c.missed then 1 else 0) ≤ c.capacity - c.actual
def total (f : Cell → Nat) (cells : List Cell) := (cells.map f).sum

theorem actual_debt (cs : List Cell) (h : ∀ c ∈ cs, valid c) :
    total Cell.actual cs + total Cell.charged cs +
    total (fun c => if c.missed then 1 else 0) cs ≤ total Cell.capacity cs := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    have hhead := h c (by simp)
    have tail := ih (fun x hx => h x (by simp [hx]))
    rcases hhead with ⟨hcap,hdebt⟩
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

def ones : List Bool → Nat
  | [] => 0
  | x::xs => (if x then 1 else 0) + ones xs
def pad : List Bool → Nat → List Bool
  | [], _ => []
  | true::xs, n => true :: pad xs n
  | false::xs, 0 => false :: xs
  | false::xs, n+1 => true :: pad xs n

inductive Covers : List Bool → List Bool → Prop
  | nil : Covers [] []
  | keep {x : Bool} {xs ys : List Bool} : Covers xs ys → Covers (x::xs) (x::ys)
  | add {xs ys : List Bool} : Covers xs ys → Covers (false::xs) (true::ys)

theorem covers_refl (xs : List Bool) : Covers xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .keep ih

theorem pad_correct (xs : List Bool) (n : Nat) (hb : ones xs + n ≤ xs.length) :
    Covers xs (pad xs n) ∧ ones (pad xs n) = ones xs + n := by
  induction xs generalizing n with
  | nil =>
    have : n=0 := by simpa [ones] using hb
    subst n
    exact ⟨.nil,rfl⟩
  | cons x xs ih =>
    cases x with
    | true =>
      simp [ones] at hb
      have t := ih n (by omega)
      exact ⟨.keep t.1,by simp [pad,ones,t.2];omega⟩
    | false =>
      cases n with
      | zero =>
        exact ⟨.keep (covers_refl xs),by simp [pad,ones]⟩
      | succ n =>
        simp [ones] at hb
        have t := ih n (by omega)
        exact ⟨.add t.1,by simp [pad,ones,t.2];omega⟩

theorem exact_exception_set (xs : List Bool) (k : Nat)
    (hlo : ones xs ≤ k) (hhi : k ≤ xs.length) :
    ∃ ys, Covers xs ys ∧ ones ys = k := by
  obtain ⟨a,b⟩ := pad_correct xs (k-ones xs) (by omega)
  exact ⟨_,a,by omega⟩

#print axioms actual_debt
#print axioms exact_exception_set
end Affine66
