import FirstRow
import Bridge

namespace Q8LedgerProfile
open Q8PlaneParity Q8ProfileCertificate
private def ledgerFace (i j : Ax) (x : Nat) : Row353.Face :=
  (8*x+i.val,8*x+j.val,8*(x+2^i.val)+j.val,8*(x+2^j.val)+i.val)

private theorem listed (i j : Ax) (h : j.val<i.val) (x : Nat) (hx : x∈bases i j) :
    ledgerFace i j x ∈ Row353.faces := by
  have h1 := List.mem_filter.mp hx
  have h2 := List.mem_filter.mp h1.1
  have hi : x.testBit i.val = false := by simpa using h2.2
  have hj : x.testBit j.val = false := by simpa using h1.2
  apply List.mem_flatMap.mpr
  refine ⟨i.val,List.mem_range.mpr i.isLt,List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr h,?_⟩⟩
  apply List.mem_filterMap.mpr
  exact ⟨x,h2.1,by simp [hi,hj,ledgerFace]⟩

private theorem rearrange (a b c d : Bool) : xor (xor a d) (xor b c) =
    xor (xor a b) (xor c d) := by cases a <;> cases b <;> cases c <;> cases d <;> rfl
private theorem forward (g : Graph) (i j : Ax) (x : Nat) :
    faceBit g (boundary i j x) = Row353.odd g (ledgerFace i j x) := rearrange .. 
private theorem swap (g : Graph) (i j : Ax) (x : Nat) :
    faceBit g (boundary i j x) = faceBit g (boundary j i x) := by
  change xor _ _ = xor _ _; exact Bool.xor_comm ..
theorem real_syndrome (g : Graph) (hs : Row353.hasSyndrome g) : represents Row353.switched g := by
  intro i j hn x hx
  by_cases h : j.val<i.val
  · simpa only [forward] using hs (ledgerFace i j x) (listed i j h x hx)
  · have h' : i.val<j.val := by have ne : i.val ≠ j.val := fun eq => hn (Fin.ext eq); omega
    have hflip : x∈bases j i := by simpa [bases,anchors,List.mem_filter,and_comm,and_left_comm,and_assoc] using hx
    rw [swap g i j x,swap Row353.switched i j x,forward,forward]
    exact hs _ (listed j i h' x hflip)
theorem actual_row353_no_A (g : Graph) (hs : Row353.hasSyndrome g) : ¬ isA g :=
  no_A_from_repair _ _ (real_syndrome g hs) (by rw [row353_fifteen]; decide)

#print axioms actual_row353_no_A
end Q8LedgerProfile
