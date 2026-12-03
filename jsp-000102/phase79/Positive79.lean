import Budget79
namespace Positive79
open Core75 Fold75 Bound75 Repair75 Shared78 Charge79 Inside79 Gauge78
open Pivot79 (colors switch fit)
set_option maxRecDepth 5400
set_option maxHeartbeats 950000
theorem recover (H r:Graph)(p:Mark)(i:Axis)(h:fit H r i p):Budget79.matched r H p i:=by
  intro x hx a ne
  rw [Pivot79.onSwitch,h x hx a ne]
  cases on r x a <;>cases slope p x a <;>decide
theorem count (u v w p q b:Mark)(h:colors u v w p q b):
    (∀x∈V,exclusive (p x) (q x) (b x)) ∧
    2*volume (unite p q b)=volume u+volume v+volume w:=by
  have test:∀a b c:Bool,(a && b)=false →(a && c)=false→(b && c)=false →
       exclusive a b c ∧ 2*(a||b||c).toNat=(a^^b).toNat+(a^^c).toNat+(b^^c).toNat:=by decide +kernel
  have aux(x:Nat)(hx:x∈V):exclusive (p x) (q x) (b x) ∧
      2*(unite p q b x).toNat=(u x).toNat+(v x).toNat+(w x).toNat:=by
    obtain ⟨a,b',c,d,e,f⟩:=h x hx
    rw [d,e,f];exact test _ _ _ a b' c
  refine ⟨fun x hx=>(aux x hx).1,?_⟩
  have eq:=totalCong V _ _ (fun x hx=>(aux x hx).2)
  rw [scale,add,add] at eq
  exact eq
structure Data (i j k:Axis)(g r s t H:Graph)(p q w:Mark) : Prop where
  odd:allOdd H
  ex:∀x∈V,exclusive (p x) (q x) (w x)
  fit1:fit H r i p
  fit2:fit H s j q
  fit3:fit H t k w
  cap:volume (unite p q w)≤15
  localCost:3*volume (unite p q w)≤distance g r+distance g s+distance g t
  first:distance g H+distance g (switch H p)+distance g (switch H q)+distance g (switch H w)+
      2*volume (unite p q w)≤2*(distance g r+distance g s+distance g t)+2*E (volume (unite p q w))
  second:distance g H+5*volume (unite p q w)≤distance g r+distance g s+distance g t+
      2*E (volume (unite p q w))
theorem data (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (short1:part (common i j) (diff r s)≤31)
    (short2:part (common i k) (diff r t)≤31)
    (short3:part (common j k) (diff s t)≤31):
    ∃H p q w,Data i j k g r s t H p q w:=by
  obtain ⟨u,a1,b1,c1⟩:=Cut79.choose _ _ ij r s ro so short1
  obtain ⟨v,a2,b2,c2⟩:=Cut79.choose _ _ ik r t ro to' short2
  obtain ⟨w,a3,b3,c3⟩:=Cut79.choose _ _ jk s t so to' short3
  obtain ⟨col,H,o,x,y,z⟩:=Pivot79.gauge i j k ij ik jk r s t u v w a1 a2 a3 b1 b2 b3 ro so to'
  obtain ⟨e,f⟩:=count _ _ _ _ _ _ col
  have l:=Cut79.bound _ _ ij g r s
  have m:=Cut79.bound _ _ ik g r t
  have n:=Cut79.bound _ _ jk g s t
  obtain ⟨c,d⟩:=Budget79.total g H r s t _ _ _ i j k ij ik jk e (recover _ _ _ _ x)
     (recover _ _ _ _ y) (recover _ _ _ _ z) (by omega)
  exact ⟨H,_,_,_,o,e,x,y,z,by omega,by omega,c,d⟩
theorem compare (n:Nat)(cap:n≤15):E n≤n ∨ 2*E n+16≤5*n:=by
  have test:∀u:Fin 16,E u.val≤u.val ∨ 2*E u.val+16≤5*u.val:=by decide +kernel
  exact test ⟨n,by omega⟩
theorem bound (i j k:Axis)(g r s t H:Graph)(p q w:Mark)
    (d:Data i j k g r s t H p q w)(tau:Nat)(low:∀h,allOdd h→tau≤distance g h):
    min (2*tau) (tau+16)≤distance g r+distance g s+distance g t:=by
  have a:=low H d.odd
  have b:=low _ (Pivot79.oddSwitch H p d.odd)
  have c:=low _ (Pivot79.oddSwitch H q d.odd)
  have e:=low _ (Pivot79.oddSwitch H w d.odd)
  have v:=compare _ d.cap
  have f:=d.first
  have h:=d.second
  omega
#print axioms data
#print axioms bound
end Positive79
