import Centered67

namespace ExactCenter67
open Centered67
set_option maxRecDepth 10000

/-- XOR by root XOR 16 carries the requested centre back to the stored centre. -/
def translate (root x : Vertex) : Vertex :=
  ⟨(x.val ^^^ root.val ^^^ 16) % 64, Nat.mod_lt _ (by decide)⟩

/-- Build each of the six 32-bit physical edge lists at their lower endpoints. -/
def atRoot (root : Vertex) : Graph :=
  (List.finRange 6).map (fun i =>
    ((List.finRange 64).map fun x =>
      if !x.val.testBit i.val && on witness (translate root x) i
      then 2^(slot x i) else 0).sum)

/-- Every translated edge agrees with its source and all 64 translated graphs
    meet the three physical conditions. -/
theorem translatedEdge (root x : Vertex) (i : Axis) :
    on (atRoot root) x i = on witness (translate root x) i := by
  native_decide +revert

theorem attains (root : Vertex) :
    edgeCount (atRoot root) = 130 ∧ squareFree (atRoot root) = true ∧ Full (atRoot root) root := by
  unfold Full
  native_decide +revert

/-- Exact maximum for each prescribed six-cube vertex. The 132 upper bound
    and the completeness up to coordinate isometry of the two high-edge
    catalogues are the external classification premises. -/
theorem prescribed
    (max132 : ∀ g : Graph, squareFree g = true → edgeCount g ≤ 132)
    (cover : ∀ g : Graph, squareFree g = true → 131 ≤ edgeCount g → edgeCount g ≤ 132 →
      ∃ h ∈ atlas, Nonempty (Chart g h)) (x : Vertex) :
    (∀ g : Graph, squareFree g = true → Full g x → edgeCount g ≤ 130) ∧
    (∃ g : Graph, squareFree g = true ∧ Full g x ∧ edgeCount g = 130) := by
  constructor
  · intro g sq full
    exact upper g x full (max132 g sq) (cover g sq)
  · obtain ⟨n, sq, full⟩ := attains x
    exact ⟨atRoot x, sq, full, n⟩

#print axioms translatedEdge
#print axioms attains
#print axioms prescribed
end ExactCenter67

