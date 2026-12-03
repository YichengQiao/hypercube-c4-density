import Positive79
import One79
namespace Threshold79
open Core75 Bound75 Shared78
set_option maxHeartbeats 800000
set_option maxRecDepth 4100
theorem triple (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (tau:Nat)(low:∀h,allOdd h→tau≤distance g h):
    min (min (2*tau) (tau+16)) 48 ≤ distance g r+distance g s+distance g t:=by
  by_cases high:48≤distance g r+distance g s+distance g t
  · omega
  have a:=Cut79.bound i j ij g r s
  have b:=Cut79.bound i k ik g r t
  have c:=Cut79.bound j k jk g s t
  by_cases p:16≤distance g r
  · obtain ⟨H,h,v⟩:=One79.cheaper j k i jk (Ne.symm ij) (Ne.symm ik) g s t r so to' ro (by omega) (by omega)
    have l:=low H h;omega
  by_cases q:16≤distance g s
  · obtain ⟨H,h,v⟩:=One79.cheaper i k j ik ij (Ne.symm jk) g r t s ro to' so (by omega) (by omega)
    have l:=low H h;omega
  by_cases u:16≤distance g t
  · obtain ⟨H,h,v⟩:=One79.cheaper i j k ij ik jk g r s t ro so to' (by omega) (by omega)
    have l:=low H h;omega
  obtain ⟨H,x,y,z,v⟩:=Positive79.data i j k ij ik jk g r s t ro so to' (by omega) (by omega) (by omega)
  have l:=Positive79.bound i j k g r s t H x y z v tau low
  omega
theorem sharp (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (tau:Nat)(low:∀h,allOdd h→tau≤distance g h):
    min (2*tau) 33 ≤ distance g r+distance g s+distance g t:=by
  have v:=triple i j k ij ik jk g r s t ro so to' tau low
  omega
theorem half (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (small:distance g r+distance g s+distance g t≤32):
    ∃H,allOdd H ∧ 2*distance g H≤distance g r+distance g s+distance g t:=by
  apply Classical.byContradiction
  intro bad
  let L:=distance g r+distance g s+distance g t
  have low(h:Graph)(ho:allOdd h):L/2+1≤distance g h:=by
    have a:¬2*distance g h≤L:=fun z=>bad ⟨h,ho,z⟩
    omega
  have v:=sharp i j k ij ik jk g r s t ro so to' (L/2+1) low
  unfold L at v
  omega
theorem thirty (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (low:∀h,allOdd h→15≤distance g h):
    30≤distance g r+distance g s+distance g t:=
  sharp i j k ij ik jk g r s t ro so to' 15 low
#print axioms triple
#print axioms sharp
#print axioms half
#print axioms thirty
end Threshold79
