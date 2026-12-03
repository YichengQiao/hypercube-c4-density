import Boundary69

namespace ShoreLower69
open Full62 QuarterCuts69
open Transfer63 (tot totalAdd)
open Boundary69 (joins shore)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem splitSum (v : List Nat) (i : Axis) (s : Bool) (f : Nat → Nat) :
    tot (half v i s) f + tot (half v i (!s)) f = tot v f := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    cases s <;> cases q : x.testBit i.val <;>
      simp [tot, half, List.filter_cons, q] at * <;> omega

private theorem othersSwap (h i j : Axis) : others h i j = others j i h := by
  simp [others, Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

private theorem firstNe (d h i j : Axis) (hd : d ∈ others h i j) : d ≠ h := by
  simp [others] at hd
  exact hd.2.1.1

/-- The same five columns on the i-side can be partitioned by j or by h. -/
theorem exchange (g : Graph) (h i j : Axis) (s t b : Bool) :
    horizontal g h i j s t + horizontal g h i j s (!t) =
    horizontal g j i h s b + horizontal g j i h s (!b) := by
  unfold horizontal
  rw [othersSwap h i j, ← totalAdd, ← totalAdd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  unfold column loc
  rw [splitSum, splitSum]

private theorem loList (d i j : Axis) (ne : d≠i ∧ d≠j ∧ i≠j) (s b : Bool) :
    (List.finRange 32).map (Lift69.vertex d i j s b false) = loc d i j s b := by
  native_decide +revert

theorem vertical (g : Graph) (d i j : Axis) (ne : d≠i ∧ d≠j ∧ i≠j) (s b : Bool) :
    Quarter69.vertical (Lift69.restrict g d i j s b) = column g d i j s b := by
  unfold column
  rw [← loList d i j ne s b]
  simp only [tot, Quarter69.vertical, Quarter69.sumOn, Lift69.restrict,
    List.map_map, Function.comp_def]

/-- Split the shore perpendicular to the heavy direction. Each half is a
    square-free six-cube, with j as its internal vertical direction. -/
theorem ceiling (facts : Quarter69.UpperInputs) (g : Graph) (sq : Full62.free g)
    (h i j : Axis) (s t : Bool) (ne : h≠i ∧ h≠j ∧ i≠j) :
    shore g h i j s t ≤ 264 := by
  have nh : j≠i ∧ j≠h ∧ i≠h := ⟨Ne.symm ne.2.2, Ne.symm ne.2.1, Ne.symm ne.1⟩
  have bound (b : Bool) : horizontal g j i h s b + column g j i h s b ≤ 132 := by
    have e := facts.cube132 _ (Lift69.free g sq j i h nh s b)
    rw [Lift69.horizontal g j i h nh, vertical g j i h nh] at e
    exact e
  have v : column g j i h s false + column g j i h s (!false) = joins g i j s :=
    splitSum (half (lows j) i s) h false _
  have a := bound false
  have b := bound (!false)
  unfold Boundary69.shore
  rw [exchange g h i j s t false]
  omega

theorem shoreSum (g : Graph) (h i j : Axis) (s t : Bool)
    (ne : h≠i ∧ h≠j ∧ i≠j)
    (light : ∀ d, d ≠ h → Physical66.direction g d = 85) :
    shore g h i j s t + shore g h i j (!s) t = 510 := by
  have a := total g h i j s t ne (fun d hd => light d (firstNe d h i j hd))
  have b : joins g i j s + joins g i j (!s) = Physical66.direction g j :=
    splitSum (lows j) i s _
  rw [light j (Ne.symm ne.2.1)] at b
  unfold Boundary69.shore
  omega

theorem floor (facts : Quarter69.UpperInputs) (g : Graph) (sq : Full62.free g)
    (h i j : Axis) (s t : Bool) (ne : h≠i ∧ h≠j ∧ i≠j)
    (light : ∀ d, d ≠ h → Physical66.direction g d = 85) :
    246 ≤ Boundary69.shore g h i j s t := by
  have a := ceiling facts g sq h i j (!s) t ne
  have b := shoreSum g h i j s t ne light
  omega

#print axioms shoreSum
#print axioms floor
end ShoreLower69
