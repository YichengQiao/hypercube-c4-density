import Eleven67

namespace Paper67

/-- Theorem 1 of the accompanying paper, on the original labelled edge selection. -/
theorem facet (bounds : Eleven67.SixBounds) (g : Full62.Graph) (sq : Full62.free g)
    (h i : Full62.Axis) (ne : i≠h) (heavy : Physical66.direction g h=88)
    (lights : ∀ k : Full62.Axis, k≠h → Physical66.direction g k=85) (s : Bool) :
    let holes := Relabel67.holeCount g h i s
    let q := Relabel67.normalize g h i
    let boards := Address67.layers q
    let a := Columns67.edgeCount (boards (!s) false)
    let b := Columns67.edgeCount (boards (!s) true)
    (11 ≤ holes ∧ holes ≤ 29) ∧ 7*Layer67.horizontal (boards s) ≤ 13*holes+1592 ∧
      (holes=11 → (a=132 ∧ (b=131 ∨ b=132)) ∨ (b=132 ∧ a=131)) := by
  dsimp only
  refine ⟨Eleven67.profileA bounds g sq h i ne heavy lights s, ?_,
    Eleven67.opposite bounds g sq h i ne lights s⟩
  let q := Relabel67.normalize g h i
  have hs := Relabel67.squares g h i sq
  have cc := Address67.consistent q hs s
  have horizontal := Address67.horizontalClean q hs s
  have vert := Address67.verticalClean q hs s
  have price (l : Bool) (b : Fin 2) :
      Measure67.sumP (Address67.layers q s) (Facet67.shore l b) ≤ 792 := by
    have z := bounds.shore _ (cc l) (horizontal l) b
    simpa [Measure67.sumP, Measure67.sumOn, Facet67.shore, Function.comp_def] using z
  have p := Layer67.facetPrice _ _ cc horizontal vert price
  change 7 * Layer67.horizontal (Address67.layers q s) ≤ 13 * Relabel67.holeCount g h i s + 1592
  have count : Measure67.holes (Address67.holes q s) = Relabel67.holeCount g h i s :=
    Relabel67.holes g h i ne s
  rw [← count]
  exact p

#print axioms facet
end Paper67
