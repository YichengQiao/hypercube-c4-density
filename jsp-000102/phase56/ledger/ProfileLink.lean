import FirstRow
import Orbit
namespace Row353.Profile
open Q8PlaneParity
open Q8ProfileCertificate

-- The actual list of images of the switches under the signed coordinate permutation.
def moved : Row353.Graph := fun e => ([1,2,3,515,1024,1025,1026,1027,1036,1044,1045,1046,1060,1061,1062] : List Nat).contains e

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem source_shape : Row353.faces.all (fun f =>
    Row353.odd moved f == Row353.Orbit.canonicalWords.contains (Row353.Orbit.faceWord f))=true := by decide +kernel

private theorem ins (i j : Ax) (lt : i.val<j.val) (x : Nat) (b : x∈bases i j) :
    Row353.Orbit.makeFace j i x∈Row353.faces := by
  obtain ⟨h1,hj⟩ := List.mem_filter.mp b
  obtain ⟨range,hi⟩ := List.mem_filter.mp h1
  apply List.mem_flatMap.mpr
  refine ⟨j.val,List.mem_range.mpr j.isLt,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨i.val,List.mem_range.mpr lt,?_⟩
  exact List.mem_filterMap.mpr ⟨x,range,by simp_all [Row353.Orbit.makeFace]⟩

private theorem shuffle : ∀a b c d : Bool,
  xor (xor a b) (xor c d)=xor (xor c a) (xor b d) := by decide
private theorem uniform (g : Row353.Graph) (i j : Ax) (x : Nat) :
    faceBit g (boundary i j x)=Row353.odd g (Row353.Orbit.makeFace j i x) :=
  shuffle _ _ _ _

private theorem dirpair {p : Ax×Ax} (hp : p∈axPairs) : p.1.val<p.2.val := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact of_decide_eq_true (List.mem_filter.mp hj).2

private theorem families (g r : Row353.Graph)
    (h : ∀f∈Row353.faces, (!(Row353.odd g f))=Row353.odd r f) :
    FamilyMatch r g := by
  have hb : targetBoard g=repairBoard r := by
    unfold targetBoard repairBoard
    apply List.map_congr_left
    intro p hp
    apply List.map_congr_left
    intro x hx
    rw [uniform,uniform]
    exact h _ (ins _ _ (dirpair hp) _ hx)
  unfold FamilyMatch
  rw [hb]

theorem physical_family_match (g : Row353.Graph) (h : Row353.hasSyndrome g) :
    FamilyMatch Row353.switched g := families g _ h

theorem canonical_family_match (g : Row353.Graph) (h : Row353.Orbit.canonicalSyndrome g) :
    FamilyMatch moved g := by
  apply families
  intro f hf
  rw [h f hf]
  exact (beq_iff_eq.mp ((List.all_eq_true.mp source_shape) f hf)).symm

theorem moved_fifteen : crossings (col moved)=15 := by decide +kernel

theorem canonical_no_A (g : Row353.Graph) (h : Row353.Orbit.canonicalSyndrome g) : ¬isA g :=
  no_A_from_families moved g (canonical_family_match g h) (by rw [moved_fifteen];decide)

theorem representative_no_A (g : Row353.Graph) (h : Row353.hasSyndrome g) : ¬isA g :=
  row353_no_A g (physical_family_match g h)

#print axioms canonical_no_A
#print axioms representative_no_A
end Row353.Profile

