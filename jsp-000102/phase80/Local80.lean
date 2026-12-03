import Project80
namespace Local80
open Core75 Fold75 Degree75 Shared78 Inside79 Charge79
open Pivot79 (switch)
open Budget79 (matched cost limit)
set_option maxRecDepth 5500
set_option maxHeartbeats 1250000
def cross (m:Mark)(i j k a:Axis)(x:Nat):=if a=i ∨ a=j ∨ a=k then 0 else twiceIn m a x
theorem localBound : ∀x y z u v w a b c d:Bool,
    exclusive x y z → exclusive u v w → exclusive a b c →
    let l:=x || y || z
    let r:=u || v || w
    let n:=l.toNat+r.toNat
    let e:=(l && r).toNat
    let k:=if a || b || c then n else 0
    let c0:=if a || b || c then 0 else e
    let X:=move d x u
    let Y:=move d y v
    let Z:=move d z w
    let h:=(if a then 0 else X)+(if b then 0 else Y)+(if c then 0 else Z)
    d.toNat+X+Y+Z+n ≤ 2*h+2*c0+2*k ∧
    2*d.toNat+2*n ≤ 2*h+2*e+2*c0+2*k:=by decide +kernel
theorem tally (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(col:∀x∈V,exclusive (p x) (q x) (w x))
    (r0:matched r H p i)(s0:matched s H q j)(t0:matched t H w k)
    (a:Axis)(x:Nat)(hx:x∈V):
    let m:=unite p q w
    let T:=D g r a x+D g s a x+D g t a x
    D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x
      ≤ 2*T+2*cross m i j k a x+2*K m i j k a x ∧
    2*D g H a x+2*N m a x≤2*T+2*twiceIn m a x+2*cross m i j k a x+2*K m i j k a x:=by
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
  let G:=if decide (a=i) || decide (a=j) || decide (a=k) then 0 else twiceIn m a x
  have tt:G=cross m i j k a x:=by simp [G,cross,or_assoc]
  have e:=localBound _ _ _ _ _ _ _ _ _ (diff g H x a) (col x hx) (col _ (small x a hx)) ex
  dsimp only at e
  rw [←Budget79.cost,←Budget79.cost,←Budget79.cost] at e
  let B:=(if decide (a=i) then 0 else D g (switch H p) a x)+
         (if decide (a=j) then 0 else D g (switch H q) a x)+
         (if decide (a=k) then 0 else D g (switch H w) a x)
  let z:=if decide (a=i) || decide (a=j) || decide (a=k) then N m a x else 0
  change D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x
      ≤ 2*B+2*G+2*z ∧
    2*D g H a x+2*N m a x≤2*B+2*twiceIn m a x+2*G+2*z at e
  have h:B≤D g r a x+D g s a x+D g t a x:=Nat.add_le_add
    (Nat.add_le_add (limit g H r p i a x hx r0) (limit g H s q j a x hx s0))
    (limit g H t w k a x hx t0)
  unfold z at e;rw [key,tt] at e;unfold m at e
  dsimp only;omega
#print axioms tally
end Local80
