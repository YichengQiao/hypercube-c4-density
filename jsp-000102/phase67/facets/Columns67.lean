import Facet67

namespace Columns67
open Shore67
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def sumOn (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum
abbrev Four := Bool → Facet67.Layers
def flip (x : V) (i : Fin 6) : V :=
  ⟨(x.val ^^^ 2^i.val) % 64, Nat.mod_lt _ (by decide)⟩
def Consistent (G : V → V) : Prop :=
  ∀ (x : V) (i : Fin 6), (G x).val.testBit i.val = (G (flip x i)).val.testBit i.val

def shoreDegree (G : V → V) (b : Nat) : Nat := sumOn (sites b) (fun x => wt (G x).val)
def edgeCount (G : V → V) : Nat := shoreDegree G 0
def column (G : V → V) (i : Fin 6) : Nat :=
  sumOn (sites 0) (fun x => ((G x).val.testBit i.val).toNat)
def direction (G : Four) (i : Fin 6) : Nat :=
  column (G false false) i + column (G false true) i +
  column (G true false) i + column (G true true) i

theorem sumAdd (xs : List α) (f g : α → Nat) :
    sumOn xs (fun x => f x + g x) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp only [sumOn, List.map_cons, List.sum_cons] at ih ⊢; omega

private theorem zeroSum (xs : List α) : sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x t ih => simpa [sumOn] using ih

theorem commute (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumOn xs (fun x => sumOn ys (f x)) = sumOn ys (fun j => sumOn xs (fun x => f x j)) := by
  induction xs with
  | nil => exact (zeroSum ys).symm
  | cons x t ih =>
    change sumOn ys (f x)+sumOn t _ = sumOn ys (fun j => f x j + sumOn t (fun z => f z j))
    rw [sumAdd, ih]

private theorem wtSix (x : V) :
    wt x.val = sumOn (List.finRange 6) (fun i => (x.val.testBit i.val).toNat) := by
  decide +revert +kernel

private theorem permSum {l m : List Nat} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

private theorem flipPerm (i : Fin 6) : ((sites 0).map (fun x => flip x i)).Perm (sites 1) := by
  decide +revert +kernel

theorem decomposition (G : V → V) (b : Nat) :
    shoreDegree G b = sumOn (List.finRange 6) (fun i =>
    sumOn (sites b) (fun x => ((G x).val.testBit i.val).toNat)) := by
  simpa only [shoreDegree, wtSix] using
    (commute (sites b) (List.finRange 6) (fun x i => ((G x).val.testBit i.val).toNat))

/-- The two physical endpoints of each axis edge contribute once on each shore. -/
theorem shore_eq (G : V → V) (h : Consistent G) : shoreDegree G 1 = edgeCount G := by
  unfold edgeCount
  rw [decomposition, decomposition]
  apply congrArg (sumOn (List.finRange 6))
  funext i
  have perm := (flipPerm i).map (fun x => ((G x).val.testBit i.val).toNat)
  have eq := (permSum perm).symm
  have hc (x : V) : ((G (flip x i)).val.testBit i.val).toNat =
      ((G x).val.testBit i.val).toNat := congrArg Bool.toNat (h x i).symm
  simpa only [List.map_map, Function.comp_def, hc, sumOn] using eq

theorem four510 (G : Four) (per : ∀ i, direction G i = 85) :
    edgeCount (G false false) + edgeCount (G false true) +
    edgeCount (G true false) + edgeCount (G true true) = 510 := by
  have tot : sumOn (List.finRange 6) (direction G) = 510 := by
    rw [show direction G = (fun _ => 85) from funext per]
    decide +kernel
  unfold direction at tot
  simp only [sumAdd] at tot
  unfold edgeCount
  simpa only [decomposition, column] using tot

#print axioms shore_eq
#print axioms four510
end Columns67

