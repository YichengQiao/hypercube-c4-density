import Flat89
namespace Single90
open Flat89

theorem placements (es: List Nat) (a b r:Word)
    (size:count es a+count es b=14) (small:count es a≤count es b)
    (star:count es r=7) (limit:count es (common b r)≤2)
    (crossing:count es (flip a (flip b r))=13) :
    count es (outside a (flip b r)) + 4 = count es a + count es (common b r) ∧
    count es (outside a (flip b r)) ≤ 5 ∧ 2 ≤ count es a := by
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

theorem paired (es:List Nat) (a b r:Word)
    (size:count es a+count es b=14)
    (star:count es r=7)
    (optimal:14≤count es (flip a r)+count es (flip b r))
    (least:count es (flip a r)+count es (flip b r)=14 →
      count es a ≤ count es (flip a r))
    (four:count es (common a r)=4) : count es (common b r)≤2 := by
  have split : ∀ (b:Word) (xs:List Nat), count xs (common b r)+count xs (outside b r)= count xs b := by
    intro b xs
    induction xs with
    | nil => simp [count]
    | cons i xs ih =>
      have h : (common b r i).toNat + (outside b r i).toNat = (b i).toNat := by
        unfold common outside
        cases b i <;> cases r i <;> rfl
      simp only [count,List.map_cons,List.sum_cons] at *
      omega
  have := split b es
  have := split a es
  have := copy es b r
  have := copy es a r
  omega

#print axioms placements
#print axioms paired
end Single90
