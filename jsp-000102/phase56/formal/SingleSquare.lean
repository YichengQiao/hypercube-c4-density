import FixedPair
import BitBridge

namespace Q8SingleSquare
open Q8Certificate Q8Directions Q8FixedPair

def nearRows (v : Vertex) : List Vertex :=
  if v = 39 then 167 :: exampleRows v else if v = 167 then 39 :: exampleRows v else exampleRows v

private def basic (r : Rows) (u : Vertex) : Bool :=
  decide (r u).Nodup && (r u).all fun v =>
    decide (u ∈ r v) && (List.range 8).any fun i => decide ((u.val ^^^ v.val) = 2^i)

private theorem basic_sound (r : Rows) (allRows : (List.finRange 256).all (basic r) = true) :
    CubeSubgraph r := by
  have hl (u : Vertex) : (r u).Nodup ∧ ∀ v ∈ r u, u ∈ r v ∧ unitStep u v := by
    have h := List.all_eq_true.mp allRows u (List.mem_ofFn.mpr ⟨u,rfl⟩)
    simpa [basic,unitStep,List.all_eq_true,List.any_eq_true] using h
  exact ⟨fun u => (hl u).1, fun u v h => ((hl u).2 v h).1, fun u v h => ((hl u).2 v h).2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem near_valid : CubeSubgraph nearRows := basic_sound _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem size_and_profile : (edgeList nearRows).length = 683 ∧ descending nearRows = A := by
  have ht : (edgeList nearRows).length = 683 := by decide +kernel
  have allLarge : ∀ i : Fin 8, 85 ≤ directionCount nearRows i.val := by decide +kernel
  have heavy : directionCount nearRows 1 = 88 := by decide +kernel
  have hm := count_mem_descending nearRows (1 : Fin 8)
  change directionCount nearRows 1 ∈ descending nearRows at hm
  rw [heavy] at hm
  refine ⟨ht,?_⟩
  rcases profile_of_minimum nearRows near_valid ht (fun ⟨i,hi⟩ => by have := allLarge i; omega) with h|h|h
  · exact h
  · simp [h,B] at hm
  · simp [h,C] at hm

def flipInt (v : Vertex) (i : Fin 8) : Vertex :=
  Fin.ofNat' 256 (v.val ^^^ 2^i.val)

def full (r : Rows) (f : BitBridge.FaceIndex) : Bool :=
  let x := f.1
  let y := flipInt x f.2.1
  let z := flipInt x f.2.2
  let w := flipInt y f.2.2
  decide (y ∈ r x ∧ z ∈ r x ∧ w ∈ r y ∧ w ∈ r z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unique_full : BitBridge.faceIndices.filter (full nearRows) = [(37,1,7)] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem has_cycle : HasFourCycle nearRows := by
  refine ⟨37,39,167,165,by decide,by decide,?_,?_,?_,?_⟩ <;> unfold Adj <;> decide +kernel

#print axioms near_valid
#print axioms size_and_profile
#print axioms unique_full
#print axioms has_cycle
end Q8SingleSquare
