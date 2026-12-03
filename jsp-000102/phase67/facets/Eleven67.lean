import Address67
import Relabel67

namespace Eleven67
open Full62 Shore67
set_option maxRecDepth 16000

/-- The two external Q6 results. A graph is given by six incident bits at each of its
    64 vertices. Neither field concerns Q8, A profiles, nor any catalogue of Q7 graphs. -/
structure SixBounds : Prop where
  edge : ∀ (M : V → V), Columns67.Consistent M → SquareFree M → Columns67.edgeCount M ≤ 132
  shore : ∀ (M : V → V), Columns67.Consistent M → SquareFree M → ∀ b : Fin 2,
    Measure67.sumOn (sites b.val) (fun x => Measure67.localPrice (wt (M x).val)) ≤ 792

private theorem sheetCost (G : Facet67.Layers) (l : Bool) (b : Fin 2) :
    Measure67.sumP G (Facet67.shore l b) =
    Measure67.sumOn (sites b.val) (fun x => Measure67.localPrice (wt (G l x).val)) := by
  simp [Measure67.sumP, Measure67.sumOn, Facet67.shore, Function.comp_def]

private theorem capacities (bounds : SixBounds) (g : Graph) (sq : free g) :
    (∀ s l, Columns67.edgeCount (Address67.layers g s l) ≤ 132) ∧
    (∀ s l b, Measure67.sumP (Address67.layers g s) (Facet67.shore l b) ≤ 792) := by
  constructor
  · intro s l
    exact bounds.edge _ (Address67.consistent g sq s l) (Address67.horizontalClean g sq s l)
  · intro s l b
    rw [sheetCost]
    exact bounds.shore _ (Address67.consistent g sq s l) (Address67.horizontalClean g sq s l) b

/-- Physical lower endpoints in the original coordinates. -/
theorem elevenEvery (bounds : SixBounds) (g : Graph) (sq : free g) (h i : Axis)
    (ne : i≠h) (lights : ∀ k : Axis, k≠h → Physical66.direction g k=85) (s : Bool) :
    11 ≤ Relabel67.holeCount g h i s := by
  let q := Relabel67.normalize g h i
  have hs := Relabel67.squares g h i sq
  have cap := capacities bounds q hs
  have low := Address67.profileA q hs (Relabel67.lights g h i ne lights) cap.1 cap.2 s
  exact Nat.le_trans low (Nat.le_of_eq (Relabel67.holes g h i ne s))

private def lower (h : Axis) := (List.range 256).filter (fun x=> !x.testBit h.val)
private theorem splitAddresses (h i : Axis) (ne : i≠h) :
   ((Relabel67.addresses h i false) ++ (Relabel67.addresses h i true)).Perm (lower h) := by
  native_decide +revert
private theorem lowerSize (h : Axis) : (lower h).length=128 := by native_decide +revert
private theorem balance (xs : List Nat) (f : Nat→Bool) :
    (xs.filter (fun x=> !(f x))).length + (xs.map (fun x=>(f x).toNat)).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases v : f x <;> simp [v] at * <;> omega

theorem forty (g : Graph) (h i : Axis) (ne : i≠h) (heavy : Physical66.direction g h = 88) :
    Relabel67.holeCount g h i false + Relabel67.holeCount g h i true = 40 := by
  have p:=((splitAddresses h i ne).filter (fun x=> !(on g x h))).length_eq
  rw [List.filter_append,List.length_append] at p
  have sums:=balance (lower h) (fun x=>on g x h)
  change ((lower h).map (fun x=>(on g x h).toNat)).sum = 88 at heavy
  rw [lowerSize,heavy,←p] at sums
  unfold Relabel67.holeCount
  omega

theorem profileA (bounds : SixBounds) (g : Graph) (sq : free g) (h i : Axis) (ne : i≠h)
    (heavy : Physical66.direction g h=88)
    (lights : ∀ k : Axis, k≠h → Physical66.direction g k=85) (s : Bool) :
    11 ≤ Relabel67.holeCount g h i s ∧ Relabel67.holeCount g h i s ≤ 29 := by
  have a:=elevenEvery bounds g sq h i ne lights false
  have b:=elevenEvery bounds g sq h i ne lights true
  have tot:=forty g h i ne heavy
  cases s <;> omega

/-- At eleven holes the opposite Q6 edge counts are fixed up to order. -/
theorem opposite (bounds : SixBounds) (g : Graph) (sq : free g) (h i : Axis) (ne : i≠h)
    (lights : ∀ k : Axis, k≠h → Physical66.direction g k=85) (s : Bool)
    (eleven : Relabel67.holeCount g h i s = 11) :
    let M := Address67.layers (Relabel67.normalize g h i) (!s)
    let a := Columns67.edgeCount (M false)
    let b := Columns67.edgeCount (M true)
    (a=132 ∧ (b=131 ∨ b=132)) ∨ (b=132 ∧ a=131) := by
  let q := Relabel67.normalize g h i
  have hs := Relabel67.squares g h i sq
  have cap := capacities bounds q hs
  have price := Layer67.facetPrice _ _ (Address67.consistent q hs s)
    (Address67.horizontalClean q hs s) (Address67.verticalClean q hs s) (cap.2 s)
  have hn : Measure67.holes (Address67.holes q s)=11 := (Relabel67.holes g h i ne s).trans eleven
  rw [hn] at price
  have tot := Columns67.four510 (Address67.layers q) (fun j =>
    (Address67.direction_eq q j).trans (Relabel67.lights g h i ne lights j))
  apply Facet67.oppositeAtEleven (Layer67.horizontal (Address67.layers q s)) _ _ _ (cap.1 (!s) false) (cap.1 (!s) true) price
  cases s <;> unfold Layer67.horizontal <;> simp only [Bool.not_true,Bool.not_false] <;> omega

#print axioms elevenEvery
#print axioms forty
#print axioms profileA
#print axioms opposite
end Eleven67
