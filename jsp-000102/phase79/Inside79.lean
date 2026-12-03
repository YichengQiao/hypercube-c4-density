import Cut79
import Gauge78
namespace Inside79
open Core75 Shared78 Orbit78 Boundary78 Gauge78
set_option maxHeartbeats 650000
set_option maxRecDepth 4300
abbrev Mark := Nat→Bool
def twiceIn (m:Mark)(a:Axis)(x:Nat):=(m x && m (step x a)).toNat
def sizeIn (l:List Axis)(m:Mark)(x:Nat):=total l (fun a=>twiceIn m a x)
def countIn (l:List Axis)(m:Mark):=walk l (sizeIn l m)
theorem side (l:List Axis)(m:Mark)(x:Nat)(a:Axis):
    walk l (twiceIn m a) x≤ct l m x:=by
  apply mono;intro y
  unfold twiceIn;cases m y <;>cases m (step y a) <;>decide
theorem one (l:List Axis)(m:Mark)(x:Nat)(a:Axis):
    walk l (twiceIn m a) (step x a)=walk l (twiceIn m a) x:=by
  rw [←shift]
  have t(y:Nat):twiceIn m a (step y a)=twiceIn m a y:=by simp [twiceIn,twice,Bool.and_comm]
  simp only [t]
theorem localBd (l:List Axis)(m:Mark)(x:Nat)(h:ct l m x≤32):
    countIn l m x≤2*E (ct l m x):=by
  induction l generalizing x with
  | nil=>exact Nat.zero_le _
  | cons a l ih=>
    change ct l m x+ct l m (step x a)≤32 at h
    have w:=ih x (by omega)
    have z:=ih (step x a) (by omega)
    have d:=side l m x a
    have f:=side l m (step x a) a
    rw [one] at f
    have q:=edgeRec _ _ h
    have t:sizeIn (a::l) m=(fun x=>twiceIn m a x+sizeIn l m x):=rfl
    unfold countIn at *
    rw [walk,t,mix,mix,one]
    change _ ≤ 2*E (ct l m x+ct l m (step x a))
    omega
theorem increasing (a b:Nat)(ab:a≤b)(small:b≤32):E a≤E b:=by
  have z:=edgeRec a (b-a) (by omega)
  rw [show a+(b-a)=b by omega] at z
  omega
theorem internal (m:Mark)(h:volume m≤32):
    total V (sizeIn axes m)≤2*E (volume m):=by
  have bd(x:Nat)(hx:x∈V):countIn axes m x≤2*E (volume m):=by
    have b:ct axes m x≤volume m:=limited axes Sites75.nodup x hx (fun y=>(m y).toNat)
    have q:=increasing _ _ b h
    have y:=localBd axes m x (by omega)
    omega
  have w:=totalLe V _ _ bd
  rw [countIn,times,const] at w
  change 256*total V (sizeIn axes m)≤256*(2*E (volume m)) at w
  omega
#print axioms internal
end Inside79
