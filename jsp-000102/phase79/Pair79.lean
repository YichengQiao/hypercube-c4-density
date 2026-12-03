import Pay79
import LargeChoice79
import Charge79
namespace Pair79
open Core75 Bound75 Shared78 Slice79 Large79
open Charge79 (D)
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000
def wgt (g r s t:Graph):Ledger:=fun a x=>D g r a x+D g s a x+D g t a x
theorem cost (g r s t:Graph):
    total axes (bill (wgt g r s t))=2*(distance g r+distance g s+distance g t):=by
  change Charge79.sum (wgt _ _ _ _)=_
  unfold wgt
  simp only [Charge79.plus,Charge79.totalD]
  omega
theorem cover (l:List Axis)(w:Ledger)(i j k:Axis)(ki:k≠i)(kj:k≠j)
    (m:∀a∈l,a≠i∧a≠j)(g r s:Graph)(f:Mark)(p:potential i j (diff r s) f)
    (dom:∀a x,D g r a x+D g s a x≤w a x):Pay79.Cover l w f k:=by
  have aux(x:Nat)(hx:x∈V)(a:Axis)(h:a≠i∧a≠j):(slope f x a).toNat≤w a x:=by
    rw [←p x hx a ((memCommon _ _ _).mpr h)]
    apply Nat.le_trans _ (dom a x)
    unfold D diff
    cases on r x a <;>cases on s x a <;>cases on g x a <;>decide
  exact ⟨fun x hx a ha=>aux x hx a (m a ha),fun x hx=>aux x hx k ⟨ki,kj⟩⟩
theorem dichotomy (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)
    (l:List Axis)(same:(k::l).Perm (common i j))(nd:(k::i::j::l).Nodup)(len:l.length=5)
    (out:∀a∈l,a≠i∧a≠j∧a≠k)
    (g r s t:Graph)(ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (short:distance g r+distance g s+distance g t<64)
    (w:Ledger)(eq:w=wgt g r s t)(lim:total V (T l w)+bill w i+bill w j+bill w k<128):
    (∃H,allOdd H ∧ distance g H≤distance g r+distance g s) ∨
      128≤total V (T l w)+2*bill w k:=by
  obtain ⟨f,hf⟩:=discrepancy _ _ _ _ ro so
  rcases LargeChoice79.dichotomy i j k ij ik jk l same g r s t ro so to' short f hf with h|⟨x,hx,bad⟩
  · exact .inl h
  obtain ⟨u,hu⟩:=discrepancy _ _ _ _ ro to'
  obtain ⟨v,hv⟩:=discrepancy _ _ _ _ so to'
  have fc:=cover l w i j k (Ne.symm ik) (Ne.symm jk)
    (fun a ha=>⟨(out a ha).1,(out a ha).2.1⟩) g r s f hf (by intro a y;rw [eq,wgt];omega)
  have uc:=cover l w i k j (Ne.symm ij) jk
    (fun a ha=>⟨(out a ha).1,(out a ha).2.2⟩) g r t u hu (by intro a y;rw [eq,wgt];omega)
  have vc:=cover l w j k i ij ik
    (fun a ha=>(out a ha).2) g s t v hv (by intro a y;rw [eq,wgt];omega)
  have tri:=Slice79.triangle l i j k len out r s t f u v hf hu hv
  exact .inr (Pay79.region l len w i j k nd f u v fc uc vc tri lim x hx bad)
#print axioms dichotomy
end Pair79
