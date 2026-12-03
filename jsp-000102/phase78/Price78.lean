import Std
namespace Price78
set_option maxRecDepth 11500
set_option maxHeartbeats 5000000
def table : Nat→ List Nat
  | 0=>[0,0]
  | 1=>[0,1,0]
  | 2=>[0,2,2,2,0]
  | 3=>[0,3,4,5,4,5,4,3,0]
  | 4=>[0,4,6,8,8,10,10,10,8,10,10,10,8,8,6,4,0]
  | 5=>[0,5,8,11,12,15,16,17,16,19,20,21,20,21,20,19,16,19,20,21,20,21,20,19,16,17,16,15,12,11,8,5,0]
  | 6=>[0,6,10,14,16,20,22,24,24,28,30,32,32,34,34,34,32,36,38,40,40,42,42,42,40,42,42,42,40,40,38,36,32,36,38,40,40,42,42,42,40,42,42,42,40,40,38,36,32,34,34,34,32,32,30,28,24,24,22,20,16,14,10,6,0]
  | _=>[]
def p (n u:Nat):=(table n)[u]?.getD 0
theorem recurrence (n a b:Nat)(six:n<6)(a0:a≤2^n)(b0:b≤2^n):
    p (n+1) (a+b)≤p n a+p n b+(a-b)+(b-a):=by
  have k:∀d:Fin 6,∀u v:Fin (2^d.val+1),
     p (d.val+1) (u.val+v.val)≤p d.val u.val+p d.val v.val+(u.val-v.val)+(v.val-u.val):=by decide +kernel
  exact k ⟨n,six⟩ ⟨a,Nat.lt_succ_of_le a0⟩ ⟨b,Nat.lt_succ_of_le b0⟩
theorem small (u:Nat)(s:u≤64)(b:p 6 u ≤ 14):
    let v:=min u (64-u)
    14*v≤3*p 6 u ∧ (0<v→6≤p 6 u):=by
  have k:∀x:Fin 65,p 6 x.val≤14 →
     14*min x.val (64-x.val)≤3*p 6 x.val ∧ (0<min x.val (64-x.val)→6≤p 6 x.val):=by decide +kernel
  exact k ⟨u,by omega⟩ b
theorem medium (u:Nat)(s:u≤64)(b:p 6 u ≤ 26):
    3*min u (64-u)≤p 6 u:=by
  have k:∀x:Fin 65,p 6 x.val≤26 → 3*min x.val (64-x.val)≤p 6 x.val:=by decide +kernel
  exact k ⟨u,by omega⟩ b
#print axioms recurrence
end Price78
