import Charge79
import Pivot79
namespace Budget79
open Core75 Fold75 Degree75 Shared78 Inside79 Charge79
open Pivot79 (switch onSwitch)
set_option maxRecDepth 4800
set_option maxHeartbeats 1250000
def matched (r H:Graph)(p:Mark)(i:Axis):=∀x∈V,∀a,a≠i→on r x a=on (switch H p) x a
theorem cost (g H:Graph)(p:Mark)(a:Axis)(x:Nat):
    D g (switch H p) a x=move (diff g H x a) (p x) (p (step x a)):=by
  simp [D,diff,move,onSwitch,slope,Bool.xor_assoc]
theorem limit (g H r:Graph)(p:Mark)(i a:Axis)(x:Nat)(hx:x∈V)(r0:matched r H p i):
    (if decide (a=i) then 0 else D g (switch H p) a x)≤D g r a x:=by
  by_cases p:a=i
  · simp [p]
  simp [p,D,diff,r0 x hx a p]
theorem tally (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(col:∀x∈V,exclusive (p x) (q x) (w x))
    (r0:matched r H p i)(s0:matched s H q j)(t0:matched t H w k)
    (a:Axis)(x:Nat)(hx:x∈V):
    let m:=unite p q w
    let T:=D g r a x+D g s a x+D g t a x
    D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x
      ≤ 2*T+2*twiceIn m a x+2*K m i j k a x ∧
    2*D g H a x+2*N m a x≤2*T+4*twiceIn m a x+2*K m i j k a x:=by
  have ex:exclusive (decide (a=i)) (decide (a=j)) (decide (a=k)):=by
    by_cases u:a=i
    · simp [exclusive,u,ij,ik]
    by_cases v:a=j
    · simp [exclusive,v,Ne.symm ij,jk]
    by_cases y:a=k
    · simp [exclusive,y,Ne.symm ik,Ne.symm jk]
    simp [exclusive,u,v,y]
  let m:=unite p q w
  have key:(if decide (a=i) || decide (a=j) || decide (a=k) then N m a x else 0)=K m i j k a x:=by
    simp [K,or_assoc]
  have e:=edge _ _ _ _ _ _ _ _ _ (diff g H x a) (col x hx) (col _ (small x a hx)) ex
  dsimp only at e
  rw [←cost,←cost,←cost] at e
  let B:=(if decide (a=i) then 0 else D g (switch H p) a x)+
         (if decide (a=j) then 0 else D g (switch H q) a x)+
         (if decide (a=k) then 0 else D g (switch H w) a x)
  let z:=if decide (a=i) || decide (a=j) || decide (a=k) then N m a x else 0
  change D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x
      ≤ 2*B+2*twiceIn m a x+2*z ∧
    2*D g H a x+2*N m a x≤2*B+4*twiceIn m a x+2*z at e
  have h:B≤D g r a x+D g s a x+D g t a x:=Nat.add_le_add
    (Nat.add_le_add (limit g H r p i a x hx r0) (limit g H s q j a x hx s0))
    (limit g H t w k a x hx t0)
  unfold z at e;rw [key] at e;unfold m at e
  dsimp only;omega
theorem total (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(col:∀x∈V,exclusive (p x) (q x) (w x))
    (r0:matched r H p i)(s0:matched s H q j)(t0:matched t H w k)
    (size:volume (unite p q w)≤32):
    let n:=volume (unite p q w)
    let L:=distance g r+distance g s+distance g t
    distance g H+distance g (switch H p)+distance g (switch H q)+distance g (switch H w)+2*n
      ≤ 2*L+2*Gauge78.E n ∧
    distance g H+5*n≤L+2*Gauge78.E n:=by
  have v:=tally g H r s t p q w i j k ij ik jk col r0 s0 t0
  have a:=Charge79.le _ _ (fun a x hx=>(v a x hx).1)
  have b:=Charge79.le _ _ (fun a x hx=>(v a x hx).2)
  simp only [plus,Charge79.times,totalD,totalN] at a b
  have c:=totalI _ size
  have d:=totalK (unite p q w) i j k
  dsimp only;omega
#print axioms total
end Budget79
