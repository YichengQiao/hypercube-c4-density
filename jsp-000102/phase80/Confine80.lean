import Split80
namespace Confine80
open Core75 Fold75 Repair75 Bound75 Shared78 Charge79 Inside79 Gauge78 Positive79
set_option maxRecDepth 5800
set_option maxHeartbeats 890000
theorem data (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (u:Mark)(a1:potential i j (diff r s) u)(b1:volume u≤10)
    (c1:3*volume u≤part (common i j) (diff r s))
    (short2:part (common i k) (diff r t)≤31)
    (short3:part (common j k) (diff s t)≤31):
    ∃H p q w,Data i j k g r s t H p q w ∧
      (∀x∈V,u x=true→unite p q w x=true):=by
  obtain ⟨v,a2,b2,c2⟩:=Cut79.choose _ _ ik r t ro to' short2
  obtain ⟨w,a3,b3,c3⟩:=Cut79.choose _ _ jk s t so to' short3
  obtain ⟨col,H,o,x,y,z⟩:=Pivot79.gauge i j k ij ik jk r s t u v w a1 a2 a3 b1 b2 b3 ro so to'
  obtain ⟨e,f⟩:=count _ _ _ _ _ _ col
  have l:=Cut79.bound _ _ ij g r s
  have m:=Cut79.bound _ _ ik g r t
  have n:=Cut79.bound _ _ jk g s t
  obtain ⟨c,d⟩:=Budget79.total g H r s t _ _ _ i j k ij ik jk e (recover _ _ _ _ x)
     (recover _ _ _ _ y) (recover _ _ _ _ z) (by omega)
  refine ⟨H,_,_,_,⟨o,e,x,y,z,by omega,by omega,c,d⟩,?_⟩
  intro y hY hit
  have h:=(col y hY).2.2.2.1
  rw [hit]at h
  have test:∀a b c:Bool,true=(a^^b)→(a||b||c)=true:=by decide +kernel
  exact test _ _ _ h
def stable (m:Mark)(b:Axis):=∀x∈V,m x=true→∀y∈V,m y=true→x.testBit b.val=y.testBit b.val
theorem fix (m:Mark)(b:Axis)(fixed:¬Split80.varies m b):stable m b:=by
  have z(x:Nat)(hx:x∈V)(mx:m x=true):0<volume (Square79.side m b (x.testBit b.val)):=by
    have t:=Sites75.one V List.nodup_range x hx (fun y=>(Square79.side m b (x.testBit b.val) y).toNat)
    change _ ≤ volume (Square79.side m b (x.testBit b.val)) at t
    simp only [Square79.side,mx,beq_self_eq_true,Bool.true_and,Bool.toNat_true] at t
    omega
  intro x vx px y vy py
  have l:=z x vx px
  have r:=z y vy py
  unfold Split80.varies at fixed
  cases h:x.testBit b.val <;>cases e:y.testBit b.val <;> simp only [h,e] at * <;>omega
def noPendant (g:Graph)(R:Axis→Graph):=∀i j k,i≠j→i≠k→j≠k→
  distance g (R i)+distance g (R j)+distance g (R k)=31→
  ∀H p q w,Data i j k g (R i) (R j) (R k) H p q w →
  ∀b,b=i∨b=j∨b=k→¬Split80.Pendant g H p q w i j k b
theorem confine (g:Graph)(R:Axis→Graph)(rp:Empty79.repairs g R)(lo:Empty79.low g)(obs:noPendant g R)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)
    (L:distance g (R i)+distance g (R j)+distance g (R k)=31)
    (f:Mark)(pf:potential i j (diff (R i) (R j)) f)(small:volume f≤10)
    (size:3*volume f≤part (common i j) (diff (R i) (R j))):
    ∀b,b=i∨b=j∨b=k→stable f b:=by
  have c:=Cut79.bound _ _ ik g (R i) (R k)
  have d:=Cut79.bound _ _ jk g (R j) (R k)
  obtain ⟨H,p,q,w,z,sub⟩:=data _ _ _ ij ik jk g _ _ _ (rp i).2 (rp j).2 (rp k).2
    f pf small size (by omega) (by omega)
  intro b hb
  have no:¬Split80.varies (unite p q w) b:=by
    intro vary
    have v:=Split80.variation _ _ _ ij ik jk _ _ _ _ _ _ _ _ z lo (by omega) b hb vary
    exact obs _ _ _ ij ik jk L _ _ _ _ z b hb (v.2 (by omega))
  intro x hx p0 y hy q0
  exact fix _ _ no _ hx (sub _ hx p0) _ hy (sub _ hy q0)
#print axioms confine
end Confine80
