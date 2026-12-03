import Column81
namespace Pack82
open Core75 Fold75 Shared78 Degree75 Columns79 Defect80
set_option maxRecDepth 5500
set_option maxHeartbeats 900000

def w (a b : Axis) := if a=3 ∨ b=3 then 2 else 1
def load (g : Graph) (a : Axis) (x : Nat) := total axes (fun b=>w a b*defect g a b x)

theorem pack (g K : Graph) (ok : allOdd K) :
    Charge79.sum (load g)≤4*Charge79.sum (fun a x=>if diff g K x a then load g a x else 0):=by
  let t:=fun a b=>w a b*total V (term g K a b)
  have ab(a b:Axis):w a b*total V (defect g a b)≤2*t a b+2*t b a:=by
    have q:=totalLe V _ _ (square g K ok a b)
    rw [add,add,add,repeatSum,repeatSum] at q
    have z:w a b=w b a:=by simp only [w,or_comm]
    unfold t;rw [←z]; unfold w;split <;> omega
  let pair:=fun (h:Axis→Axis→Nat)=>total axes fun a=>total axes fun b=>h a b
  have z:pair (fun a b=>w a b*total V (defect g a b))≤pair (fun a b=>2*t a b+2*t b a):=
    totalLe _ _ _ (fun a _=>totalLe _ _ _ (fun b _=>ab a b))
  have left:pair (fun a b=>w a b*total V (defect g a b))=Charge79.sum (load g):=by
    apply totalCong;intro a _
    simp only [←scale V]
    exact swapTotals _ _ _
  have flip:pair (fun a b=>t b a)=pair t:=swapTotals _ _ _
  have right:pair t=Charge79.sum (fun a x=>if diff g K x a then load g a x else 0):=by
    unfold pair Charge79.sum t;apply totalCong;intro a _
    simp only [←scale V]
    rw [swapTotals];apply totalCong;intro x _
    unfold term load;split <;>simp_all only [Bool.false_eq_true,↓reduceIte,const,Nat.mul_zero]
  rw [left]at z
  simp only [pair,add,scale]at z
  change Charge79.sum (load g)≤2*pair t+2*pair (fun a b=>t b a)at z
  rw [flip,right]at z
  omega

theorem paid (G K R:Graph)(ok:allOdd K)
    (cap:∀a:Axis,∀x:Fin 256, diff G K x a=true →
       load G a x ≤5+(if a=3 then Charge79.D G R a x else 0)):
    Charge79.sum (load G)≤8*(5*distance G K+colCost G R 3):=by
  let bonus:=fun a x=>if a=(3:Axis) then Charge79.D G R a x else 0
  have b:Charge79.sum bonus=2*colCost G R 3:=by
    unfold Charge79.sum bonus
    have u(a:Axis)(_ : a∈axes): total V (fun x=>if a=3 then Charge79.D G R a x else 0)=
        if a=3 then total V (Charge79.D G R a) else 0:=by split <;> simp [*,const]
    rw [totalCong _ _ _ u,pick axes (by decide +kernel) 3 (fun a=>total V (Charge79.D G R a)),if_pos (by decide +kernel)]
    exact price G R 3
  have r(a:Axis)(x:Nat)(hx:x∈V):
      (if diff G K x a then load G a x else 0)≤5*Charge79.D G K a x+bonus a x:=by
    have c:=cap a ⟨x,List.mem_range.mp hx⟩
    unfold bonus Charge79.D
    cases e:diff G K x a <;> simp_all [Charge79.D]
  have p:=pack G K ok
  have u:=totalLe axes _ _ (fun a _=>totalLe V _ _ (r a))
  simp only [add,scale] at u
  change Charge79.sum _ ≤ 5*Charge79.sum (Charge79.D G K)+Charge79.sum bonus at u
  rw [Charge79.totalD,b] at u
  have ub := Nat.le_trans p (Nat.mul_le_mul_left 4 u)
  have m:=Project80.parts G K 3
  omega

theorem optimal (G H:Graph)(k:Nat)(h:allOdd H)
    (d:distance G H=5*k)(z:colCost G H 3=k)
    (n:Charge79.sum (load G)=208*k)
    (cap:∀a:Axis,∀x:Fin 256,load G a x ≤5+(if a=3 then Charge79.D G H a x else 0)):
    Star81.preferred G H 3:=by
  refine ⟨⟨h,?_⟩,?_⟩
  · intro K ok
    have u:=paid G K H ok (fun a x _=>cap a x)
    omega
  intro K ok eq
  have u:=paid G K K ok (by
    intro a x e
    have c:=cap a x
    unfold Charge79.D at c ⊢
    simp only [e,↓reduceIte]
    split <;> simp_all <;> cases b:diff G H x.val 3 <;> simp_all <;> omega)
  omega
#print axioms optimal
end Pack82
