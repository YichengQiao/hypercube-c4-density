import Local80
namespace Pair80
open Core75 Shared78 Inside79 Charge79
open Pivot79 (switch)
open Budget79 (matched)
open Local80 (cross tally)
set_option maxRecDepth 5000
set_option maxHeartbeats 980000
theorem sums (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(col:∀x∈V,exclusive (p x) (q x) (w x))
    (r0:matched r H p i)(s0:matched s H q j)(t0:matched t H w k):
    let n:=volume (unite p q w)
    let L:=distance g r+distance g s+distance g t
    distance g H+distance g (switch H p)+distance g (switch H q)+distance g (switch H w)+2*n
      ≤ 2*L+sum (cross (unite p q w) i j k) ∧
    2*distance g H+10*n≤2*L+sum (cross (unite p q w) i j k)+sum (twiceIn (unite p q w)):=by
  have v:=tally g H r s t p q w i j k ij ik jk col r0 s0 t0
  have a:=Charge79.le _ _ (fun a x hx=>(v a x hx).1)
  have b:=Charge79.le _ _ (fun a x hx=>(v a x hx).2)
  simp only [plus,Charge79.times,totalD,totalN] at a b
  have d:=totalK (unite p q w) i j k
  dsimp only;omega
theorem separate (m:Mark)(i j k b:Axis)(axis:b=i∨b=j∨b=k):
    sum (cross m i j k)+Square79.arm m b≤sum (twiceIn m):=by
  have a(d:Axis):total V (cross m i j k d)+(if d=b then Square79.arm m b else 0)≤Square79.arm m d:=by
    by_cases z:d=b
    · subst d;unfold cross;simp [axis,const]
    rw [if_neg z,Nat.add_zero]
    unfold cross Square79.arm
    exact totalLe V _ _ (by intro x _;split <;>omega)
  have z:=totalLe axes _ _ (fun d _=>a d)
  rw [add,pick _ Sites75.nodup,if_pos (Sites75.member b)]at z
  exact z
theorem split (m:Mark)(i j k b:Axis)(axis:b=i∨b=j∨b=k)(cap:volume m≤32):
    sum (cross m i j k)≤2*(Gauge78.E (volume (Square79.side m b true))+
                          Gauge78.E (volume (Square79.side m b false))):=by
  have v:=Square79.halves m b
  have a:=totalI (Square79.side m b true) (by omega)
  have c:=totalI (Square79.side m b false) (by omega)
  have u:=Square79.addUp m b
  have t:=separate m i j k b axis
  omega
#print axioms sums
#print axioms split
end Pair80
