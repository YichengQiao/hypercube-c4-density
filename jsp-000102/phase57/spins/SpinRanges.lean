import SpinFactors

namespace SpinFactors
def Good (p : Nat → Bool) (lo n : Nat) := ∀i : Fin n, p (lo+i.val)=true
def runs (p : Nat → Bool) (lo n : Nat) :=
  (List.range n).all fun i => p (lo+i)

theorem fromRun (p : Nat → Bool) (lo n : Nat) (h : runs p lo n=true) : Good p lo n := by
  intro i
  exact List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt)

theorem joinRuns (p : Nat → Bool) (lo a b : Nat) (left : Good p lo a)
    (right : Good p (lo+a) b) : Good p lo (a+b) := by
  intro i
  by_cases h : i.val < a
  · exact left ⟨i.val,h⟩
  · have hh : i.val-a < b := by have := i.isLt;omega
    have v := right ⟨i.val-a,hh⟩
    have eqn : (lo+a)+(i.val-a)=lo+i.val := by omega
    exact eqn ▸ v

theorem allRuns (p : Nat → Bool) (n : Nat) (h : Good p 0 n) :
    ∀ i : Fin n, p i.val =true := by
  intro i;simpa using h i
end SpinFactors
