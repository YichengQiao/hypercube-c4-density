import PairData

namespace Q8FixedPair
open Q8Certificate Q8Slices Q8Directions
def exampleRows (v : Vertex) : List Vertex := rowTable[v.val]?.getD []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows_ok : (List.finRange 256).all (rowCheck exampleRows) = true := by decide +kernel

theorem witness_valid : CubeSubgraph exampleRows ∧ ¬ HasFourCycle exampleRows :=
  checker_sound _ (fun x => List.all_eq_true.mp rows_ok x (List.mem_ofFn.mpr ⟨x,rfl⟩))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_counts : (edgeList exampleRows).length = 682 ∧
    facetCount exampleRows 7 false = 299 ∧ facetCount exampleRows 7 true = 299 ∧
    directionCount exampleRows 7 = 84 := by decide +kernel

private def commonCheck (p : Pos × Pos) : Bool :=
  decide (low p.2 ∈ exampleRows (low p.1)) && decide (high p.2 ∈ exampleRows (high p.1))
set_option maxRecDepth 100000 in
private theorem matching_edges : matching.all commonCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem distinct_endpoints : (matching.flatMap fun p => [p.1,p.2]).Nodup := by decide +kernel

/-- The matched edges already bound every extension retaining that common subgraph. -/
theorem at_most_84 (r : Rows) (g : CubeSubgraph r) (hf : ¬ HasFourCycle r)
    (keep : ∀ x y : Pos, common exampleRows x y → common r x y) :
    directionCount r 7 ≤ 84 := by
  have hm : ∀ p ∈ matching, common r p.1 p.2 := by
    intro p hp
    apply keep
    have h := List.all_eq_true.mp matching_edges p hp
    simpa [commonCheck,common,Adj] using h
  have hu := matching_bound r g hf matching hm distinct_endpoints
  have hn : matching.length = 44 := rfl
  have hv := axis_seven_le_verticals r g
  omega

/-- Fixed labelled lower and upper layers admit exactly 682 edges at the optimum. -/
def SameLayers (r : Rows) : Prop :=
  (∀ x y : Pos, Adj r (low x) (low y) ↔ Adj exampleRows (low x) (low y)) ∧
  (∀ x y : Pos, Adj r (high x) (high y) ↔ Adj exampleRows (high x) (high y))

theorem fixed_layers_no_85 (r : Rows) (g : CubeSubgraph r) (hf : ¬ HasFourCycle r)
    (he : SameLayers r) : directionCount r 7 ≤ 84 := by
  apply at_most_84 r g hf
  intro x y h
  exact ⟨(he.1 x y).mpr h.1,(he.2 x y).mpr h.2⟩

theorem exact_vertical_optimum :
    (∃ r : Rows, CubeSubgraph r ∧ ¬ HasFourCycle r ∧ SameLayers r ∧ directionCount r 7 = 84) ∧
    (∀ r : Rows, CubeSubgraph r → ¬ HasFourCycle r → SameLayers r → directionCount r 7 ≤ 84) := by
  exact ⟨⟨exampleRows,witness_valid.1,witness_valid.2,⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    witness_counts.2.2.2⟩,fixed_layers_no_85⟩

#print axioms witness_valid
#print axioms witness_counts
#print axioms at_most_84
#print axioms exact_vertical_optimum
end Q8FixedPair
