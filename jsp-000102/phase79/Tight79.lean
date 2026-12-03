import Threshold79
namespace Tight79
open Core75 Bound75 Shared78 Gauge78 Charge79 Inside79
open Pivot79 (switch)
set_option maxRecDepth 4600
set_option maxHeartbeats 900000
theorem small (n:Nat)(h:n≤15)(a:n≤E n)(b:5*n≤15+2*E n):
    (n=0 ∨ n=4 ∨ n=5) ∧ E n=n:=by
  have k:∀u:Fin 16,u.val≤E u.val→5*u.val≤15+2*E u.val →
      (u.val=0 ∨ u.val=4 ∨ u.val=5) ∧ E u.val=u.val:=by decide +kernel
  exact k ⟨n,by omega⟩ a b
structure Precise (i j k:Axis)(g r s t H:Graph)(p q w:Mark):Prop extends
    Positive79.Data i j k g r s t H p q w where
  shapes:let n:=volume (unite p q w);n=0 ∨ n=4 ∨ n=5
  internal:sum (twiceIn (unite p q w))=2*volume (unite p q w)
  h0:distance g H=15
  h1:distance g (switch H p)=15
  h2:distance g (switch H q)=15
  h3:distance g (switch H w)=15
theorem equality (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (low:∀h,allOdd h→15≤distance g h)
    (tie:distance g r+distance g s+distance g t=30):
    ∃H p q w,Precise i j k g r s t H p q w:=by
  have a:=Cut79.bound i j ij g r s
  have b:=Cut79.bound i k ik g r t
  have c:=Cut79.bound j k jk g s t
  obtain ⟨H,p,q,w,d⟩:=Positive79.data i j k ij ik jk g r s t ro so to' (by omega) (by omega) (by omega)
  have B:=low H d.odd
  have C:=low _ (Pivot79.oddSwitch H p d.odd)
  have F:=low _ (Pivot79.oddSwitch H q d.odd)
  have G:=low _ (Pivot79.oddSwitch H w d.odd)
  have x:=d.first
  have y:=d.second
  obtain ⟨sh,same⟩:=small _ d.cap (by omega) (by omega)
  refine ⟨H,p,q,w,d,sh,?_,by omega,by omega,by omega,by omega⟩
  have v:=Budget79.tally g H r s t p q w i j k ij ik jk d.ex (Positive79.recover _ _ _ _ d.fit1)
    (Positive79.recover _ _ _ _ d.fit2) (Positive79.recover _ _ _ _ d.fit3)
  have z:=Charge79.le _ _ (fun a x hx=>(v a x hx).1)
  simp only [plus,Charge79.times,totalD,totalN] at z
  have cap:=d.cap
  have e:=totalI (unite p q w) (by omega)
  have f:=totalK (unite p q w) i j k
  omega
#print axioms equality
end Tight79
