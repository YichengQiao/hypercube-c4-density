import Ledger80

namespace Transfer81
open Core75 Fold75 Shared78 Ledger80
set_option maxRecDepth 5000
set_option maxHeartbeats 850000

/-- Toggle the physical cut of S in W. -/
def flip (W : Graph) (S : Nat → Bool) : Graph :=
  fun e => W e ^^ slope S (e/8) ⟨e%8,by omega⟩

theorem flipped (W : Graph) (S : Nat → Bool) (x : Nat) (i : Axis) :
    on (flip W S) x i = (on W x i ^^ slope S x i) := by
  have hi := i.isLt
  have t : addr x i / 8 = min x (step x i) := by unfold addr;omega
  have u : (⟨addr x i %8,by omega⟩:Axis) = i := by apply Fin.ext;unfold addr;dsimp;omega
  unfold on flip
  rw [t,u]
  by_cases p : x ≤ step x i
  · rw [Nat.min_eq_left p]
  · rw [Nat.min_eq_right (by omega)]
    simp only [slope,twice,Bool.xor_comm]

theorem sameParity (W : Graph) (S : Nat → Bool) (x : Nat) (i j : Axis) :
    even (shape (on (flip W S)) i j x) = even (shape (on W) i j x) := by
  have p : ∀ a b c d x y u v : Bool,
      even (a ^^ (x ^^ y),b ^^ (u ^^ v),c ^^ (x ^^ u),d ^^ (y ^^ v)) =
      even (a,b,c,d) := by decide +kernel
  simp only [shape,flipped,slope,commute x j i,p]

theorem sameLoss (W : Graph) (S : Nat → Bool) (x : Nat) (i : Axis) :
    loss (flip W S) i x = loss W i x := by
  unfold Ledger80.loss Defect80.incident
  apply totalCong
  intro j _
  unfold Defect80.defect
  rw [sameParity]

def allThree (g : Graph) := ∀ W, represents g W → edgeCount W = 15 → minimum W 3

theorem moved (g W : Graph) (S : Nat → Bool) (p : represents g W)
    (size : edgeCount (flip W S) = 15) (x : Nat) (hx : x ∈ V) (i : Axis)
    (exposed : on (flip W S) x i = true) (bad : loss W i x < 3) : ¬allThree g := by
  have q : represents g (flip W S) := by
    intro v h a b n
    rw [sameParity]
    exact p v h a b n
  intro no
  have w := (no _ q size).2 _ ⟨i,x,hx,exposed,sameLoss W S x i⟩
  omega

/-- The full sweep, if successful, supplies the negative allThree premise.
    No shortest-word lower bound is needed before the final nearestness claim. -/
theorem smaller (g : Graph) (lo : Empty79.low g) (D : 8*53 ≤ Defect80.scaled g)
    (noZero : ∀ W, represents g W → edgeCount W = 15 → ¬occurs W 0)
    (noThree : ¬allThree g) :
    ∃ W, represents g W ∧ edgeCount W = 15 ∧ nearest g (xorWord g W) ∧
      (minimum W 1 ∨ minimum W 2) := by
  apply Classical.byContradiction
  intro h
  apply noThree
  intro W p sz
  rcases minimumLoss g W p sz D (noZero W p sz) with u | u | u
  · exact (h ⟨W,p,sz,closest g W p sz lo,.inl u⟩).elim
  · exact (h ⟨W,p,sz,closest g W p sz lo,.inr u⟩).elim
  · exact u

#print axioms moved
#print axioms smaller
end Transfer81
