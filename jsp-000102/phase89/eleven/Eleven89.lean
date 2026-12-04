import Flat89
namespace Eleven89
open Flat89

theorem transfer (es:List Nat) (a p:Word)
    (crossing:count es p = 11)
    (lower:15 ≤ count es a + count es (flip a p)) :
    2 ≤ count es (outside a p) ∧
    (count es (outside a p)=2 ↔ count es a + count es (flip a p)=15) := by
  have := copy es a p
  omega

private theorem plus {α:Type} (l:List α) (f g:α→Nat) :
    total l (fun e => f e+g e) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

@[simp] private theorem zero {α:Type} (l:List α) : total l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => change 0 + total l (fun _ => 0) = 0; simp [ih]

private theorem transpose (es:List Nat) (fs:List Word) (a:Word→Nat→Nat) :
    total es (fun e => total fs (fun f => a f e)) = total fs (fun f => total es (a f)) := by
  induction fs with
  | nil => change total es (fun _ => 0) = 0; exact zero _
  | cons x l ih =>
    change total es (fun e => a x e + total l (fun f => a f e)) =
      total es (a x)+total l (fun f => total es (a f))
    rw [plus, ih]

private theorem weights {α:Type} (l:List α) (f g:α→Nat)
    (a b c d:Nat) (bound:∀ i∈l,a+b*f i≤c*f i + d*g i) :
    a*l.length+b*total l f≤c*total l f+d*total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    have := ih (fun y hy => bound y (by simp [hy]))
    have := bound x (by simp)
    simp only [total,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one] at *
    omega

def red (es:List Nat) (fs:List Word) (f:Word) (e:Nat) :=
  if loss es fs e=3 then contribution es f e else 0

private theorem redTotal (es:List Nat) (fs:List Word) (e:Nat) :
    total fs (fun f => red es fs f e) = if loss es fs e=3 then 3 else 0 := by
  by_cases h:loss es fs e=3
  · simp only [red,h,↓reduceIte]
    exact h
  · simp [red,h]

private theorem row (es:List Nat) (fs:List Word) (f:Word)
    (up:total es (red es fs f)≤1) :
    2*total es (red es fs f) ≤ total es (contribution es f) := by
  have lt := weights es (red es fs f) (contribution es f) 0 1 0 1 (by
    intro e _
    unfold red
    split <;> omega)
  by_cases even:count es f%2=0
  · have eqn : contribution es f=(fun e => (f e).toNat) := by
      funext i;simp [contribution,even]
    rw [eqn] at lt ⊢
    change 2*total es (red es fs f)≤count es f
    have h : total es (red es fs f) ≤ count es f := by
      change total es (red es fs f) ≤ total es (fun e => (f e).toNat)
      omega
    omega
  · have eqn : contribution es f=(fun _ => 0) := by
      funext i;simp [contribution,even]
    rw [eqn, zero] at lt ⊢
    omega

theorem redPair (es:List Nat) (fs:List Word)
    (len:es.length=13) (arity:∀ f∈fs, count es f≤4)
    (target:score es fs=21) (minLoss:∀ e∈es,3≤loss es fs e) :
    ∃f∈fs,2≤total es (red es fs f) := by
  apply Classical.byContradiction
  intro neg
  have lim (f:Word) (hf:f∈fs) : total es (red es fs f)≤1 := by
    by_cases k: 2≤total es (red es fs f)
    · exact False.elim (neg ⟨f,hf,k⟩)
    · omega
  have rows := weights fs (fun f => total es (red es fs f))
    (fun f => total es (contribution es f)) 0 2 0 1 (by
      intro f hf
      have := row es fs f (lim f hf)
      simp only [Nat.zero_add,Nat.zero_mul,Nat.one_mul]
      exact this)
  rw [←transpose,←transpose] at rows
  have cols := weights es (loss es fs) (fun e => total fs (fun f => red es fs f e))
    24 0 6 2 (by
      intro e he
      have := minLoss e he
      simp only [redTotal]
      split <;> omega)
  have inc := incidence es fs arity
  simp only [Nat.zero_add,Nat.zero_mul,Nat.one_mul] at rows
  change 2*total es _ ≤ total es (loss es fs) at rows
  omega

#print axioms transfer
#print axioms redPair
end Eleven89
