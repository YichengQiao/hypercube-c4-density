import Flat89
namespace Single89
open Flat89

theorem placements (es: List Nat) (a b r:Word)
    (size:count es a+count es b=14) (small:count es a≤count es b)
    (star:count es r=7) (limit:count es (common b r)≤2)
    (crossing:count es (flip a (flip b r))=11) :
    count es (outside a (flip b r)) + 5 = count es a + count es (common b r) ∧
    count es (outside a (flip b r)) ≤ 4 ∧ 3 ≤ count es a := by
  have split : ∀ xs:List Nat, count xs (common b r)+count xs (outside b r)= count xs b := by
    intro xs
    induction xs with
    | nil => simp [count]
    | cons i xs ih =>
      have h : (common b r i).toNat + (outside b r i).toNat = (b i).toNat := by
        unfold common outside
        cases b i <;> cases r i <;> rfl
      simp only [count,List.map_cons,List.sum_cons] at *
      omega
  have := split es
  have := copy es b r
  have := copy es a (flip b r)
  omega

def hits (fs:List Word) (q:Word→Nat) (e:Nat) :=
  total fs (fun f => if q f % 2=0 then (f e).toNat else 0)

private theorem doubleCount (xs:List Nat) (fs:List Word) (q:Word→Nat) :
    total xs (hits fs q) = total fs (fun f => if q f % 2=0 then count xs f else 0) := by
  induction xs with
  | nil =>
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      simp [count,total] at ih ⊢
      exact ih
  | cons e xs ih =>
    change hits fs q e + total xs (hits fs q) = _
    rw [ih]
    clear ih
    induction fs with
    | nil => simp [hits,total]
    | cons f fs ih =>
      simp only [hits,total,List.map_cons,List.sum_cons,count] at *
      by_cases h:q f % 2=0 <;> simp only [h,↓reduceIte] <;> omega

theorem reserve (xs:List Nat) (fs:List Word) (p q:Word→Nat)
    (newly:∀ f∈fs,p f+count xs f≤q f)
    (positive:∀ e∈xs,1≤hits fs q e) :
    xs.length ≤ 2 * total fs (fun f => q f / 2 - p f / 2) := by
  have cols : xs.length ≤ total xs (hits fs q) := by
    clear newly
    induction xs with
    | nil => simp [total]
    | cons e xs ih =>
      have := positive e (by simp)
      have := ih (fun i hi => positive i (by simp [hi]))
      simp only [List.length_cons,total,List.map_cons,List.sum_cons] at *
      omega
  rw [doubleCount] at cols
  apply Nat.le_trans cols
  clear cols positive
  induction fs with
  | nil => simp [total]
  | cons f fs ih =>
    have := newly f (by simp)
    have := ih (fun i hi => newly i (by simp [hi]))
    simp only [total,List.map_cons,List.sum_cons] at *
    by_cases h:q f % 2=0 <;> simp only [h,↓reduceIte] <;> omega

#print axioms placements
#print axioms reserve
end Single89
