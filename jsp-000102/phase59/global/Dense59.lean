import Std

namespace Dense59

/-- Sparse code 8 * lower vertex + flipped coordinate. -/
def edges := (List.range 2048).filter (fun e => !Nat.testBit (e/8) (e%8))
def count (l : List Nat) (p : Nat → Bool) := (l.map fun e => (p e).toNat).sum
def axis (g : Nat → Bool) (i e : Nat) : Bool := g e && decide (e%8 = i)
def cell (g : Nat → Bool) (i j : Nat) (a b : Bool) (e : Nat) : Bool :=
  g e && decide (e%8 ≠ i) && decide (e%8 ≠ j) &&
    (Nat.testBit (e/8) i == a) && (Nat.testBit (e/8) j == b)

private theorem one (g : Nat → Bool) (i j e : Nat) (hij : i≠j) :
    (g e).toNat = (axis g i e).toNat + (axis g j e).toNat +
      (cell g i j false false e).toNat + (cell g i j false true e).toNat +
      (cell g i j true false e).toNat + (cell g i j true true e).toNat := by
  by_cases hi : e%8=i
  · have hj : e%8≠j := fun h => hij (hi.symm.trans h)
    cases hg : g e <;> simp [axis, cell, hi, hj, hg, hij]
  · by_cases hj : e%8=j
    · cases hg : g e <;> simp [axis, cell, hi, hj, hg, Ne.symm hij]
    · cases hg : g e <;> cases ha : Nat.testBit (e/8) i <;> cases hb : Nat.testBit (e/8) j <;>
        simp [axis, cell, hi, hj, hg, ha, hb]

theorem partition (l : List Nat) (g : Nat → Bool) (i j : Nat) (hij : i≠j) :
    count l g = count l (axis g i) + count l (axis g j) +
      count l (cell g i j false false) + count l (cell g i j false true) +
      count l (cell g i j true false) + count l (cell g i j true true) := by
  induction l with
  | nil => simp [count]
  | cons e l ih =>
    have h := one g i j e hij
    simp only [count, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The physical four cells of every pair of 85-edge directions have sum 513,
    and at least one has 129 edges. -/
theorem denseQuadrant (g : Nat → Bool) (i j : Nat) (hij : i≠j)
    (he : count edges g=683) (hi : count edges (axis g i)=85) (hj : count edges (axis g j)=85) :
    (count edges (cell g i j false false) + count edges (cell g i j false true) +
      count edges (cell g i j true false) + count edges (cell g i j true true) = 513) ∧
    (129 ≤ count edges (cell g i j false false) ∨ 129 ≤ count edges (cell g i j false true) ∨
     129 ≤ count edges (cell g i j true false) ∨ 129 ≤ count edges (cell g i j true true)) := by
  have h := partition edges g i j hij
  omega

/-- After choosing the signs on a positive triangle and fixing the products of
    the remaining two pairs, the four possible quadratic scores have this form. -/
theorem pairAverage (u v w : Int) :
    5 ≤ 5+u+v+w ∨ 5 ≤ 5+u-v-w ∨ 5 ≤ 5-u+v-w ∨ 5 ≤ 5-u-v+w := by omega

theorem complementaryHits (a b : Nat) (q : Int)
    (h : 2*((a:Int)+b)=21+q) (hq : 5≤q) : 7≤a ∨ 7≤b := by omega

theorem facetCap (e h l : Nat) (doubleCount : 6*e=h+l)
    (dense : h≤5*132) (other : l≤9*128) : e≤302 := by omega

#print axioms denseQuadrant
#print axioms pairAverage
#print axioms complementaryHits
#print axioms facetCap
end Dense59
