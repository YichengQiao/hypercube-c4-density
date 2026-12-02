import Triangle59
import Dense59

namespace DenseTriangle59
open Triangle59
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

def encode : List Bool → Nat
  | [] => 0
  | x::xs => x.toNat + 2 * encode xs

private theorem encode_lt (l : List Bool) : encode l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    simp only [encode,List.length_cons,Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem encode_bit (l : List Bool) (i : Nat) (hi : i<l.length) :
    (encode l).testBit i=l.getD i false := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b l ih =>
    cases i with
    | zero =>
      rw [encode,Nat.testBit_zero]
      cases b <;> simp
    | succ i =>
      rw [encode,Nat.testBit_succ]
      have hh : (b.toNat+2*encode l)/2=encode l := by
        cases b <;> simp <;> omega
      rw [hh,List.getD_cons_succ,ih i (by simpa using hi)]

def lower (x : V → Bool) : Nat := encode (List.ofFn x)
theorem lower_lt (x : V → Bool) : lower x<128 := by
  have h:=encode_lt (List.ofFn x)
  simpa [lower,List.length_ofFn] using h
theorem lower_bit (x : V → Bool) (i : V) : (lower x).testBit i.val=x i := by
  unfold lower
  rw [encode_bit _ _ (by simp)]
  simp only [List.getD,List.getElem?_ofFn, dif_pos i.isLt,Option.getD_some]

def sqSize (g : Nat → Bool) (i j : V) (a b : Bool) :=
  Dense59.count Dense59.edges (Dense59.cell g i.val j.val a b)
def goodMarks (g : Nat → Bool) (m : Marks) : Prop :=
  ∀ p ∈ pairs, 129≤sqSize g p.1 p.2 (m p.1 p.2) (m p.2 p.1)
def denseAt (g : Nat → Bool) (v : Nat) (p : P) : Nat :=
  (decide (129≤sqSize g p.1 p.2 (v.testBit p.1.val) (v.testBit p.2.val))).toNat

private theorem total_le_of (l : List α) (f h : α → Nat)
    (hle : ∀ a ∈ l, f a ≤ h a) : total l f ≤ total l h := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have u:=hle a (by simp)
    have v:=ih (fun b hb => hle b (by simp [hb]))
    exact Nat.add_le_add u v

/-- v and v+128 are the endpoints of the resulting heavy-direction edge position.
    The edge's occupancy is unrestricted. The three named triangle axes are 0,1,2. -/
theorem physicalPositive (g : Nat → Bool) (m : Marks) (hm : goodMarks g m)
    (pos : positive m) : ∃ v : Nat, v<128 ∧ 7≤total pairs (denseAt g v) := by
  obtain ⟨x,hx⟩:=positiveTriangle m pos
  refine ⟨lower x,lower_lt x,Nat.le_trans hx (total_le_of _ _ _ ?_)⟩
  intro p hp
  unfold denseAt hit
  rw [lower_bit,lower_bit]
  by_cases h : x p.1=m p.1 p.2
  · by_cases k : x p.2=m p.2 p.1
    · simp [h,k,hm p hp]
    · rw [beq_false_of_ne k]
      simp
  · rw [beq_false_of_ne h]
    simp

def choose (g : Nat → Bool) (i j : V) : Bool×Bool :=
  if 129≤sqSize g i j false false then (false,false)
  else if 129≤sqSize g i j false true then (false,true)
  else if 129≤sqSize g i j true false then (true,false) else (true,true)
def canonical (g : Nat → Bool) : Marks := fun i j =>
  if i<j then (choose g i j).1 else (choose g j i).2

theorem canonicalGood (g : Nat → Bool) (e : Dense59.count Dense59.edges g=683)
    (light : ∀ i : V, Dense59.count Dense59.edges (Dense59.axis g i.val)=85) :
    goodMarks g (canonical g) := by
  intro p hp
  obtain ⟨i,j⟩:=p
  have lt : i<j := (allPairs.2 i j).mp hp
  have h := (Dense59.denseQuadrant g i.val j.val (Nat.ne_of_lt lt) e (light i) (light j)).2
  change 129≤sqSize g i j false false ∨ 129≤sqSize g i j false true ∨
    129≤sqSize g i j true false ∨ 129≤sqSize g i j true true at h
  have hji : ¬j<i := Nat.not_lt_of_ge (Nat.le_of_lt lt)
  simp only [canonical,lt,hji,if_true,if_false]
  unfold choose
  split <;> rename_i a
  · exact a
  · split <;> rename_i b
    · exact b
    · split <;> rename_i c
      · exact c
      · simp [a,b,c] at h;exact h

theorem canonicalPositive (g : Nat → Bool) (e : Dense59.count Dense59.edges g=683)
    (light : ∀ i : V, Dense59.count Dense59.edges (Dense59.axis g i.val)=85)
    (pos : positive (canonical g)) : ∃ v : Nat, v<128 ∧ 7≤total pairs (denseAt g v) :=
  physicalPositive _ _ (canonicalGood _ e light) pos

#print axioms physicalPositive
#print axioms canonicalGood
#print axioms canonicalPositive
end DenseTriangle59
