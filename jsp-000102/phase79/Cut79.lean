import BaseTri78
namespace Cut79
open Core75 Fold75 Bound75 Repair75 Shared78
set_option maxRecDepth 4800
set_option maxHeartbeats 700000
theorem bound (i j:Axis)(ne:i≠j)(g r s:Graph):
    part (common i j) (diff r s) ≤ distance g r+distance g s:=by
  have n:=triangle r s g (common i j)
  have a:=BaseTri78.parts i j ne g r
  have b:=BaseTri78.parts i j ne g s
  omega
theorem choose (i j:Axis)(ne:i≠j)(r s:Graph)(u:oddShores r i)(v:oddShores s j)
    (cap:part (common i j) (diff r s)≤31):
    ∃f,potential i j (diff r s) f ∧ volume f≤10 ∧ 3*volume f≤part (common i j) (diff r s):=by
  obtain ⟨w,hw⟩:=discrepancy _ _ _ _ u v
  have c:=eqC _ _ _ _ hw
  let L:=common i j
  have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have six:L.length=6:=Common78.size i j ne
  have test:∀m:Fin 65,Price78.p 6 m.val≤31→3*min m.val (64-m.val)≤Price78.p 6 m.val:=by decide +kernel
  have q:part L (slope w)≤31:=by unfold L;omega
  have h:=Shrink78.aggregate L nd six w 3 1 (fun n a b=>by
    have z:3*min n (64-n)≤Price78.p 6 n:=test ⟨n,by omega⟩ (Nat.le_trans b q)
    omega)
  refine ⟨Shrink78.select L w,fun x hx a m=>(hw x hx a m).trans (Shrink78.stable L w a m x),by omega,?_⟩
  rw [c]
  change _ ≤ part L (slope w)
  omega
#print axioms choose
end Cut79
