import Total80
namespace Defect80
open Core75 Fold75 Shared78 Degree75
set_option maxRecDepth 4400
set_option maxHeartbeats 800000
def defect (g:Graph)(a b:Axis)(x:Nat):=if a=b then 0 else (even (shape (on g) a b x)).toNat
theorem swap (g:Graph)(a b:Axis)(x:Nat):defect g a b x=defect g b a x:=by
  have test:∀x y z w:Bool,even (x,y,z,w)=even (z,w,x,y):=by decide +kernel
  by_cases ab:a=b
  · simp [ab]
  unfold defect;rw [if_neg ab,if_neg (Ne.symm ab)]
  unfold shape;rw [test]
theorem move (g:Graph)(a b:Axis)(x:Nat):defect g a b (step x b)=defect g a b x:=by
  have test:∀x y z w:Bool,even (x,y,z,w)=even (y,x,z,w):=by decide +kernel
  unfold defect shape
  rw [twice,commute x b a,same g x b,same g (step x a) b,test]
def term (g H:Graph)(a b:Axis)(x:Nat):=if diff g H x a then defect g a b x else 0
theorem square (g H:Graph)(ho:allOdd H)(a b:Axis)(x:Nat)(hx:x∈V):
    defect g a b x≤term g H a b x+term g H a b (step x b)+
      term g H b a x+term g H b a (step x a):=by
  unfold term;rw [move,move,swap g b a x]
  by_cases n:a=b
  · simp [defect,n]
  have e:=ho x hx a b n
  have key:∀u v w z U V W Z:Bool,even (U,V,W,Z)=false →
     let t:=(even (u,v,w,z)).toNat
     t≤(if u^^U then t else 0)+(if v^^V then t else 0)+
       (if w^^W then t else 0)+(if z^^Z then t else 0):=by decide +kernel
  unfold defect;rw [if_neg n]
  exact key _ _ _ _ _ _ _ _ e
def incident (g:Graph)(a:Axis)(x:Nat):=total axes fun b=>defect g a b x
def scaled (g:Graph):=total axes fun a=>total V (incident g a)
theorem count (g H:Graph)(ho:allOdd H):
    scaled g≤4*Charge79.sum (fun a x=>if diff g H x a then incident g a x else 0):=by
  let t:=fun a b=>total V (term g H a b)
  have ab(a b:Axis):total V (defect g a b)≤2*t a b+2*t b a:=by
    have q:=totalLe V _ _ (square g H ho a b)
    rw [add,add,add,repeatSum,repeatSum] at q
    unfold t;omega
  let pair:=fun (h:Axis→Axis→Nat)=>total axes fun a=>total axes (h a)
  have z:pair (fun a b=>total V (defect g a b))≤pair (fun a b=>2*t a b+2*t b a):=
    totalLe _ _ _ (fun a _=>totalLe _ _ _ (fun b _=>ab a b))
  have left:pair (fun a b=>total V (defect g a b))=scaled g:=by
    apply totalCong;intro a _;exact swapTotals _ _ _
  have flip:pair (fun a b=>t b a)=pair t:=swapTotals _ _ _
  have right:pair t=Charge79.sum (fun a x=>if diff g H x a then incident g a x else 0):=by
    unfold pair Charge79.sum t;apply totalCong;intro a _
    rw [swapTotals];apply totalCong;intro x _
    unfold term incident;split <;>simp_all only [Bool.false_eq_true,↓reduceIte,const,Nat.mul_zero]
  rw [left]at z
  simp only [pair,add,scale]at z
  change scaled g≤2*pair t+2*pair (fun a b=>t b a)at z
  rw [flip,right]at z
  omega
theorem edge (g H:Graph)(ho:allOdd H)(D:8*53≤scaled g)(T:distance g H≤15):
    ∃a:Axis,∃x∈V,diff g H x a=true ∧ 4≤incident g a x:=by
  apply Classical.byContradiction;intro no
  have t(a:Axis)(x:Nat)(hx:x∈V):
      (if diff g H x a then incident g a x else 0)≤3*Charge79.D g H a x:=by
    cases e:diff g H x a
    · simp
    have z:¬4≤incident g a x:=fun zz=>no ⟨a,x,hx,e,zz⟩
    simp [Charge79.D,e];omega
  have z:=Charge79.le _ _ t
  rw [Charge79.times,Charge79.totalD]at z
  have w:=count g H ho;omega
#print axioms edge
end Defect80
