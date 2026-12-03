import Fold75

namespace Signed88
open Core75 Fold75
set_option maxRecDepth 3200
set_option maxHeartbeats 700000

/-- Only the 28 physical square parities at the center are required. -/
def OddAt (g : Graph) (x : Nat) : Prop :=
  ∀ a b : Axis, a ≠ b → even (shape (on g) a b x) = false

private theorem len : axes.length=8 := rfl
private theorem nd : axes.Nodup := by decide +kernel

def score (g : Graph) (x : Nat) (a b : Axis) :=
  equal (on g x a) (on g (step x a) b)
def row (g : Graph) (x : Nat) (a : Axis) := total axes (score g x a)

theorem rowOn (g : Graph) (x : Nat) (a : Axis) (h : on g x a = true) :
    row g x a = deg g (step x a) := by
  unfold row deg
  apply totalCong
  intro b _
  simp [score, equal, h]

theorem rowOff (g : Graph) (x : Nat) (a : Axis) (h : on g x a = false) :
    row g x a + deg g (step x a) = 8 := by
  unfold row deg
  rw [←add]
  have v := totalCong axes (fun b => score g x a b + (on g (step x a) b).toNat)
     (fun _ => 1) (by
       intro b _
       dsimp only [score]
       rw [h]
       cases on g (step x a) b <;> rfl)
  rw [v, const, len]

theorem rowSum (g : Graph) (x : Nat) (odd : OddAt g x) :
    total axes (row g x) = 36 := by
  have v (a b : Axis) :
      score g x a b + score g x b a = 1 + (if b=a then 1 else 0) := by
    by_cases e : b=a
    · subst b
      simp [score, equal, same]
    have u : ∀ p q r t : Bool, even (p,q,r,t)=false →
        equal p t + equal r q = 1 := by decide +kernel
    rw [if_neg e]
    exact u _ _ _ _ (odd a b (Ne.symm e))
  have z (a : Axis) (ha : a∈axes) :
      total axes (score g x a) + total axes (fun b => score g x b a) = 9 := by
    have t := totalCong axes _ _ (fun b _ => v a b)
    simpa only [add, const, len, pick axes nd, if_pos ha] using t
  have t := totalCong axes _ _ z
  rw [add, const, len, swapTotals axes axes (fun a b => score g x b a)] at t
  change total axes (row g x) + total axes (row g x) = 72 at t
  omega

/-- Signed adjacency applied to the degree excess over five. -/
def signedNeighbor (g : Graph) (x : Nat) (a : Axis) : Int :=
  if on g x a then (deg g (step x a) : Int) - 5 else 5 - (deg g (step x a) : Int)

theorem field (g : Graph) (x : Nat) (odd : OddAt g x) :
    (axes.map (signedNeighbor g x)).sum + 2*((deg g x : Int)-5) = 2 := by
  have each (a : Axis) :
      signedNeighbor g x a + 2*(on g x a).toNat + 3 = (row g x a : Int) := by
    cases h : on g x a
    · have k := rowOff g x a h
      simp [signedNeighbor,h]
      omega
    · have k := rowOn g x a h
      simp [signedNeighbor,h]
      omega
  have all (l : List Axis) :
      (l.map (signedNeighbor g x)).sum + 2*(total l (fun a => (on g x a).toNat) : Int)
        + 3*l.length = (total l (row g x) : Int) := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      have h := each a
      simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
      omega
  have h := all axes
  rw [len, rowSum g x odd] at h
  change (axes.map (signedNeighbor g x)).sum + 2*(deg g x : Int) + 3*8 = 36 at h
  omega

def spokes := List.finRange 4
def others := List.finRange 3
def spoke (j : Fin 4) : Axis := ⟨j.val+1, by have := j.isLt; omega⟩
def other (j : Fin 3) : Axis := ⟨j.val+5, by have := j.isLt; omega⟩

private theorem appendSum (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem partition (f : Axis → Nat) :
    total axes f = f 0 + total spokes (fun j => f (spoke j)) +
      total others (fun j => f (other j)) := by
  have h : axes = [0] ++ spokes.map spoke ++ others.map other := by decide +kernel
  rw [h]
  simp [total, List.map_map, appendSum, Function.comp_def, Nat.add_assoc]

/-- In the normalized slot the partner is across axis 0. -/
theorem center (g : Graph) (x : Nat) (odd : OddAt g x)
    (partner : on g x 0 = true)
    (selected : ∀ j, on g x (spoke j) = true)
    (sumDeg : total spokes (fun j => deg g (step x (spoke j))) ≤ 19)
    (maxPartner : deg g (step x 0) ≤ 6)
    (maxCenter : deg g x ≤ 6)
    (minOther : ∀ j, 5 ≤ deg g (step x (other j))) :
    deg g x = 6 := by
  by_cases ne : deg g x = 6
  · exact ne
  let f := fun a => (on g x a).toNat
  have b := partition f
  change deg g x = _ at b
  have one : f 0 = 1 := by simp [f, partner]
  have four : total spokes (fun j => f (spoke j)) = 4 := by
    simp [f, selected, const, spokes]
  rw [one, four] at b
  have no : total others (fun j => f (other j)) = 0 := by omega
  have alloff (j : Fin 3) (hj : j∈others) : on g x (other j) = false := by
    have nod : others.Nodup := by decide +kernel
    have h := totalLe others (fun i => if i=j then f (other i) else 0)
       (fun i => f (other i)) (by intro i _; dsimp only; split <;> omega)
    rw [pick others nod, if_pos hj, no] at h
    cases q : on g x (other j)
    · rfl
    · simp [f,q] at h
  have s := partition (row g x)
  rw [rowSum g x odd, rowOn g x 0 partner] at s
  have v := totalCong spokes _ _ (fun j _ => rowOn g x _ (selected j))
  rw [v] at s
  have t := totalLe others (fun j => row g x (other j)) (fun _ => 3) (by
    intro j hj
    have k := rowOff g x _ (alloff j hj)
    have z := minOther j
    dsimp only
    omega)
  rw [const, show others.length=3 from rfl] at t
  omega

theorem both (g : Graph)
    (odd : ∀ x ∈ V, OddAt g x)
    (partner : on g 0 0 = true)
    (selected : ∀ x < 2, ∀ j, on g x (spoke j) = true)
    (sumDeg : ∀ x < 2, total spokes (fun j => deg g (step x (spoke j))) ≤ 19)
    (maxCenter : ∀ x < 2, deg g x ≤ 6)
    (minOther : ∀ x < 2, ∀ j, 5 ≤ deg g (step x (other j))) :
    deg g 0 = 6 ∧ deg g 1 = 6 := by
  have h0 : 0 ∈ V := by simp [V]
  have h1 : 1 ∈ V := by simp [V]
  have z : step 0 0 = 1 := by decide +kernel
  have u : step 1 0 = 0 := by decide +kernel
  have v := same g 0 0
  rw [z, partner] at v
  have a : 0 < 2 := by decide
  have b : 1 < 2 := by decide
  exact ⟨center g 0 (odd 0 h0) partner (selected 0 a) (sumDeg 0 a)
                (by rw [z]; exact maxCenter 1 b) (maxCenter 0 a) (minOther 0 a),
         center g 1 (odd 1 h1) v (selected 1 b) (sumDeg 1 b)
                (by rw [u]; exact maxCenter 0 a) (maxCenter 1 b) (minOther 1 b)⟩

#print axioms both
#print axioms field
#print axioms center
end Signed88
