import Pair79
import Threshold79
namespace Envelope79
open Core75 Bound75 Shared78 Pair79 Large79
set_option maxRecDepth 6800
set_option maxHeartbeats 1400000
theorem two (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (tau:Nat)(low:∀h,allOdd h→tau≤distance g h)
    (short:distance g r+distance g s+distance g t<64):
    tau≤distance g r+distance g s ∨ tau≤distance g r+distance g t:=by
  let l:=Pivot79.outside i j k
  let w:=wgt g r s t
  have A:(k::l).Perm (common i j) ∧ (j::l).Perm (common i k) ∧
    (i::l).Perm (common j k) ∧ (i::j::k::l).Perm axes:=splitAxes i j k ij ik jk
  have len:l.length=5:=by
    have e:=A.1.length_eq
    rw [Common78.size i j ij,List.length_cons] at e
    omega
  have nd:(i::j::k::l).Nodup:=A.2.2.2.nodup_iff.mpr Sites75.nodup
  have nd1:(k::i::j::l).Nodup:=by
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢
    simp_all [Ne.symm ik,Ne.symm jk]
  have nd2:(j::i::k::l).Nodup:=by
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢
    simp_all [Ne.symm ij]
  have out:∀a∈l,a≠i∧a≠j∧a≠k:=by
    intro a ha
    simpa [l,Pivot79.outside,Sites75.member] using ha
  have lim:total V (T l w)+bill w i+bill w j+bill w k<128:=by
    rw [directions w _ _ _ _ A.2.2.2]
    unfold w;rw [Pair79.cost];omega
  have eq:w=wgt g r t s:=by funext a x;unfold w wgt;omega
  rcases dichotomy _ _ _ ij ik jk l A.1 nd1 len out g r s t ro so to' short w rfl lim with h|bad1
  · obtain ⟨H,h,e⟩:=h
    exact Or.inl (Nat.le_trans (low H h) e)
  rcases dichotomy _ _ _ ik ij (Ne.symm jk) l A.2.1 nd2 len
    (fun a ha=>⟨(out a ha).1,(out a ha).2.2,(out a ha).2.1⟩)
    g r t s ro to' so (by omega) w eq (by omega) with h|bad2
  · obtain ⟨H,h,e⟩:=h
    exact Or.inr (Nat.le_trans (low H h) e)
  omega
theorem triple (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (tau:Nat)(low:∀h,allOdd h→tau≤distance g h):
    min (min (2*tau) (tau+16)) 64 ≤ distance g r+distance g s+distance g t:=by
  by_cases high:64≤distance g r+distance g s+distance g t
  · omega
  have z:=Threshold79.triple _ _ _ ij ik jk g r s t ro so to' tau low
  have y:=two _ _ _ ij ik jk g r s t ro so to' tau low (by omega)
  have x:=two _ _ _ (Ne.symm ij) jk ik g s r t so ro to' tau low (by omega)
  have v:=two _ _ _ (Ne.symm ik) (Ne.symm jk) ij g t r s to' ro so tau low (by omega)
  have pair(a b c:Axis)(ab:a≠b)(ac:a≠c)(bc:b≠c)(R S T':Graph)
      (h:oddShores R a)(u:oddShores S b)(w:oddShores T' c)
      (total:distance g R+distance g S+distance g T'<64):
      32≤distance g R+distance g S ∨ tau≤distance g R+distance g S:=by
    by_cases large:32≤distance g R+distance g S
    · exact .inl large
    have q:=Cut79.bound _ _ ab g R S
    obtain ⟨H,o,e⟩:=One79.cheaper _ _ _ ab ac bc g R S T' h u w (by omega) total
    exact .inr (Nat.le_trans (low H o) e)
  have p:=pair _ _ _ ij ik jk r s t ro so to' (by omega)
  have q:=pair _ _ _ ik ij (Ne.symm jk) r t s ro to' so (by omega)
  have b:=pair _ _ _ jk (Ne.symm ij) (Ne.symm ik) s t r so to' ro (by omega)
  omega
#print axioms two
#print axioms triple
end Envelope79
