import Column81
namespace Sharp81
open Core75 Fold75 Shared78 Degree75 Columns79 Defect80
set_option maxRecDepth 5500
set_option maxHeartbeats 900000

def base (n : Nat) : Bool := decide (((List.range (n%8)).filter (fun a=>(n/8).testBit a)).length%2=1)
def H : Graph := Pivot79.switch base (fun v=>decide (v=0 ∨ v=132 ∨ v=136))
def G : Graph := fun n=> H n && !(decide (n∈[0,1,7,1026,1027]))
def w (a b : Axis) := if a=7 ∨ b=7 then 2 else 1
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

theorem inputs : Core75.free G ∧ allOdd H ∧ distance G H=5 ∧
    colCost G H 7=1 ∧ Parity81.value G 7=3 :=by
  have g:∀x:Fin 256,∀i j:Axis,i≠j→
    ¬(on G x.val i=true ∧ on G x.val j=true ∧ on G (step x.val i) j=true ∧ on G (step x.val j) i=true):=by native_decide
  have h:∀x:Fin 256,∀i j:Axis,i≠j→even (shape (on H) i j x.val)=false:=by native_decide
  exact ⟨fun x v=>g ⟨x,v⟩,fun x v=>h ⟨x,List.mem_range.mp v⟩,by native_decide⟩

theorem obstruction (K:Graph)(ok:allOdd K):5≤distance G K ∧ (distance G K≤5→1≤colCost G K 7):=by
  have n:Charge79.sum (load G)=208:=by native_decide
  have cap:∀a:Axis,∀x:Fin 256, load G a x ≤5+(if a=7 then 1 else 0):=by native_decide
  let bonus:=fun a x=>if a=(7:Axis) then Charge79.D G K a x else 0
  have b:Charge79.sum bonus=2*colCost G K 7:=by
    unfold Charge79.sum bonus
    have u(a:Axis)(_ : a∈axes): total V (fun x=>if a=7 then Charge79.D G K a x else 0)=
        if a=7 then total V (Charge79.D G K a) else 0:=by split <;> simp [*,const]
    rw [totalCong _ _ _ u,pick axes (by decide +kernel) 7 (fun a=>total V (Charge79.D G K a)),if_pos (by decide +kernel)]
    exact price G K 7
  have r(a:Axis)(x:Nat)(hx:x∈V):
      (if diff G K x a then load G a x else 0)≤5*Charge79.D G K a x+bonus a x:=by
    have c:=cap a ⟨x,List.mem_range.mp hx⟩
    unfold bonus Charge79.D
    cases diff G K x a <;> simp_all
  have p:=pack G K ok
  have u:=totalLe axes _ _ (fun a _=>totalLe V _ _ (r a))
  simp only [add,scale] at u
  change Charge79.sum _ ≤ 5*Charge79.sum (Charge79.D G K)+Charge79.sum bonus at u
  rw [Charge79.totalD,b] at u
  have ub := Nat.le_trans p (Nat.mul_le_mul_left 4 u)
  have m:=Project80.parts G K 7
  omega

theorem sharp : Core75.free G ∧ Star81.preferred G H 7 ∧ distance G H=5 ∧
    Parity81.value G 7=3 ∧ colCost G H 7=1 :=by
  obtain ⟨g,h,d,z,v⟩:=inputs
  refine ⟨g,⟨⟨h,?_⟩,?_⟩,d,v,z⟩
  · intro K ok
    rw [d];exact (obstruction K ok).1
  · intro K ok eq
    rw [z];exact (obstruction K ok).2 (by omega)
#print axioms pack
#print axioms sharp
end Sharp81
