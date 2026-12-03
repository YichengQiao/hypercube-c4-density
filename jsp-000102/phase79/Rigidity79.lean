import Slot79
import Large79
namespace Rigidity79
open Core75 Fold75 Bound75 Repair75 Shared78 Inside79 Charge79 Slot79
open Pivot79 (switch)
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
theorem share (p q w:Mark)(col:∀x∈V,exclusive (p x) (q x) (w x)):
    volume (unite p q w)=volume p+volume q+volume w:=by
  have test:∀x y z:Bool,exclusive x y z→(x||y||z).toNat=x.toNat+y.toNat+z.toNat:=by decide +kernel
  unfold volume;rw [←add,←add]
  exact totalCong V _ _ (fun x hx=>test _ _ _ (col x hx))
theorem forced (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(d:Tight79.Precise i j k g r s t H p q w)
    (tie:distance g r+distance g s+distance g t=30)
    (r0:agrees g r i)(s0:agrees g s j)(t0:agrees g t k):
    let m:=unite p q w
    let n:=volume m
    distance g r+n≤15 ∧ distance g s+n≤15 ∧ distance g t+n≤15 ∧
      total (Pivot79.outside i j k) (edits g H)=2*n:=by
  let m:=unite p q w
  have cuts:=Fine79.localRule g H r s t p q w i j k ij ik jk d tie
  have ri:rule g H m p i:=by
    intro x hx
    have z:=(cuts i x hx).2 (by simp)
    simpa [ij,ik] using z
  have rB:=fullCost g r H m p i d.fit1 r0 d.h1
    (fun x _ hx=>by simp [m,unite,hx]) ri
  have rj:rule g H m q j:=by
    intro x hx
    have z:=(cuts j x hx).2 (by simp)
    simpa [Ne.symm ij,jk] using z
  have sB:=fullCost g s H m q j d.fit2 s0 d.h2
    (fun x _ hx=>by simp [m,unite,hx]) rj
  have rk:rule g H m w k:=by
    intro x hx
    have z:=(cuts k x hx).2 (by simp)
    simpa [Ne.symm ik,Ne.symm jk] using z
  have tB:=fullCost g t H m w k d.fit3 t0 d.h3
    (fun x _ hx=>by simp [m,unite,hx]) rk
  have e:=share p q w d.ex
  have A:=(Large79.splitAxes i j k ij ik jk).2.2.2
  have J:=Large79.reordering A (edits g H)
  change edits g H i+(edits g H j+(edits g H k+total (Pivot79.outside i j k) (edits g H)))=sum (D g H) at J
  rw [totalD,d.h0] at J
  unfold m at rB sB tB
  dsimp only
  omega
#print axioms forced
end Rigidity79
