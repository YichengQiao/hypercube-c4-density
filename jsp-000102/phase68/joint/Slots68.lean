import Address67
import Relabel67
namespace Slots68
open Shore67 Facet67 Columns67

def halfColumn (G : Layers) (i : Fin 6) : Nat := column (G false) i + column (G true) i

private theorem point (a b c d : Bool)
    (ok : c=false → d=false → ¬(a=true ∧ b=true)) :
    a.toNat+b.toNat ≤ 1+c.toNat+d.toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem sumsLE (xs : List α) (f g : α→Nat) (h : ∀x, f x ≤ g x) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem listOnes (xs : List α) : sumOn xs (fun _=>1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn] at *; omega
private theorem bits (xs : List α) (f : α→Bool) :
    sumOn xs (fun x=>(f x).toNat) = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx:f x <;> simp [sumOn,hx,Bool.toNat] at * <;> omega

private theorem partition (i : Fin 6) :
    (sites 0 ++ (sites 0).map (fun x=>Tripod67.step x i)).Perm (List.finRange 64) := by
  decide +revert +kernel

private theorem appendSum (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih];omega

private theorem holePartition (H : V → Bool) (i : Fin 6) :
    sumOn (sites 0) (fun x=>(H x).toNat) +
    sumOn (sites 0) (fun x=>(H (Tripod67.step x i)).toNat) = Measure67.holes H := by
  have p:=Transfer63.permTotal _ _ (partition i) (fun x=>(H x).toNat)
  unfold Measure67.holes
  rw [← bits _ H]
  simpa only [sumOn,Transfer63.tot,List.map_append,appendSum,List.map_map,Function.comp_def] using p

/-- A doubled slot pays one of its two distinct physical hole addresses. -/
theorem nearColumn (G : Layers) (H : V → Bool) (v : Tripod67.VerticalClean G H) (i : Fin 6) :
    halfColumn G i ≤ 32 + Measure67.holes H := by
  have p := sumsLE (sites 0)
    (fun x=>((G false x).val.testBit i.val).toNat+((G true x).val.testBit i.val).toNat)
    (fun x=>1+(H x).toNat+(H (Tripod67.step x i)).toNat)
    (fun x=>point _ _ _ _ (v x i))
  have len : (sites 0).length=32 := by decide +kernel
  rw [sumAdd,sumAdd,sumAdd,listOnes,len] at p
  unfold halfColumn column
  rw [← holePartition H i]
  omega

/-- Genuine Q8 edges, directions, and the physical count of absent heavy edges. -/
theorem physical42 (g : Full62.Graph) (sq : Full62.free g) (s : Bool) (i : Fin 6)
    (h : Measure67.holes (Address67.holes g s)=11)
    (direction : Physical66.direction g (Address67.axis i)=85) :
    42 ≤ halfColumn (Address67.layers g (!s)) i := by
  have p:=nearColumn _ _ (Address67.verticalClean g sq s) i
  have q:=(Address67.direction_eq g i).trans direction
  unfold halfColumn at *;unfold Columns67.direction at q
  cases s <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega

/-- Arbitrary physical heavy and light-normal axes; the remaining six directions
    are reported in the canonical chart of the original input. -/
theorem every42 (g : Full62.Graph) (sq : Full62.free g) (h i : Full62.Axis) (ne : i≠h)
    (lights : ∀ k : Full62.Axis, k≠h → Physical66.direction g k=85) (s : Bool)
    (eleven : Relabel67.holeCount g h i s = 11) (k : Fin 6) :
    42 ≤ halfColumn (Address67.layers (Relabel67.normalize g h i) (!s)) k := by
  apply physical42 _ (Relabel67.squares g h i sq)
  · exact (Relabel67.holes g h i ne s).trans eleven
  · exact Relabel67.lights g h i ne lights k

#print axioms nearColumn
#print axioms physical42
#print axioms every42
end Slots68

