import Zero79
namespace One79
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

/-- Discard the larger of the two shared edit sets in stitching. -/
theorem oriented (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (g r s t:Graph) (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k)
    (small:part (common i j) (diff r s)≤31)
    (total:distance g r+distance g s+distance g t<64)
    (order:part (common i j) (diff g s)≤part (common i j) (diff g r)) :
    ∃H,allOdd H ∧ distance g H≤distance g r+distance g s:=by
  obtain ⟨f,hf,_,cut⟩:=Cut79.choose i j ij r s ro so small
  let H:=stitch r s j f
  have len:distance g H≤distance g r+distance g s:=by
    have fst:=triangle r s g (common i j)
    have snd:=cost g r s i j f
    unfold H
    omega
  obtain ⟨a,b⟩:=shores r s i j f hf ro so
  rcases uniform H i j ij a b with odd|evenH
  · exact ⟨H,odd,len⟩
  · have h:=Zero79.opposite i j ij H t evenH
      (fun x hx=>to' x (List.mem_range.mp hx) i j ij ik jk)
    have l:=triangle H t g axes
    simp only [distEq] at l
    omega

theorem cheaper (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (g r s t:Graph) (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k)
    (small:part (common i j) (diff r s)≤31)
    (total:distance g r+distance g s+distance g t<64) :
    ∃H,allOdd H ∧ distance g H≤distance g r+distance g s:=by
  rcases Nat.le_total (part (common i j) (diff g s)) (part (common i j) (diff g r)) with h|h
  · exact oriented i j k ij ik jk g r s t ro so to' small total h
  · have rev:diff s r=diff r s:=by funext x a;exact Bool.xor_comm _ _
    have small':part (common j i) (diff s r)≤31:=by rw [commC,rev];exact small
    rw [commC i j] at h
    obtain ⟨H,o,z⟩:= oriented j i k (Ne.symm ij) jk ik g s r t so ro to' small' (by omega) h
    exact ⟨H,o,by omega⟩
#print axioms cheaper
end One79
