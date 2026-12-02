import BitBridge
import Thinning

namespace Q8Formal

/-- A single global statement, with the exact threshold and the actual face list.
It reduces the decision problem without deciding either side. -/
theorem target_iff_exact_face_list :
    Q8Certificate.Question683 ↔
    ∃ r : Q8Certificate.Rows, Q8Certificate.CubeSubgraph r ∧
      (Q8Certificate.edgeList r).length = 683 ∧
      ∀ f ∈ BitBridge.faceIndices,
        ¬ CubeGeometry.SquareAt (BitBridge.liftRows r) (BitBridge.decode f.1) f.2.1 f.2.2 := by
  rw [Q8Certificate.question683_iff_exactly]
  constructor
  · rintro ⟨r,g,hfree,hsize⟩
    exact ⟨r,g,hsize,(BitBridge.all_clauses_iff_list r).mp
      ((BitBridge.graph_iff_all_clauses g).mp hfree)⟩
  · rintro ⟨r,g,hsize,hfaces⟩
    exact ⟨r,g,(BitBridge.graph_iff_all_clauses g).mpr
      ((BitBridge.all_clauses_iff_list r).mpr hfaces),hsize⟩

-- Audit the external mathematical assumptions used by these statements.
#print axioms Q8Certificate.atLeast682
#print axioms Q8Certificate.edgeList_distinct
#print axioms Q8Certificate.plus08_size
#print axioms Q8Certificate.plus08_hasCycle
#print axioms CubeGeometry.noC4_iff_all_faces
#print axioms BitBridge.witness_noC4
#print axioms BitBridge.witness_edges
#print axioms BitBridge.face_count
#print axioms target_iff_exact_face_list
end Q8Formal
