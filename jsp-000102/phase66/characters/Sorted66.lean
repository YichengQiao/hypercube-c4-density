import Normalize66
namespace Sorted66
open Full62 Normalize66 Physical66
/-- Bring an arbitrary physical A graph to the exact bit order of the standalone CNF. -/
def representative (g : Graph) (h : Axis) := graph (graph g h) 0
private theorem heavyIndex (h : Axis) : axis h (axis 0 0)=h := by decide +revert +kernel
private theorem lightIndex (h i : Axis) (hi : i≠0) : axis h (axis 0 i)≠h := by
  have q : ∀ h i : Axis, i≠0 → axis h (axis 0 i)≠h := by decide +kernel
  exact q h i hi

theorem physicalA (g : Graph) (h : Axis) (hf : free g)
    (hv : direction g h=88) (lt : ∀i : Axis,i≠h → direction g i=85) :
    free (representative g h) ∧
    ∀i : Axis,direction (representative g h) i=if i=0 then 88 else 85 := by
  constructor
  · exact squares _ 0 (squares _ h hf)
  · intro i
    unfold representative
    rw [counts,counts];split
    · rename_i eq;subst i;rw [heavyIndex];exact hv
    · rename_i hi;exact lt _ (lightIndex _ _ hi)

/-- The representative uses the two actual bit swaps on both endpoints of every edge. -/
theorem physicalEdge (g : Graph) (h : Axis) (x : Nat) (small : x<256) (i : Axis) :
    on (representative g h) x i =
    on g (vertexSwap h (vertexSwap 0 x)) (axis h (axis 0 i)) := by
  have geom : ∀v : Fin 256, vertexSwap 0 v.val<256 := by native_decide
  rw [representative,edge _ 0 x small,edge _ h _ (geom ⟨x,small⟩)]
#print axioms physicalA
#print axioms physicalEdge
end Sorted66
