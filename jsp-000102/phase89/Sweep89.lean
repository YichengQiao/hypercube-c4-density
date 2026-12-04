import Stable89
namespace Sweep89
open Core75 Fold75 Degree75 Repair75 Shared78 Subset85 Slack86
set_option maxHeartbeats 2200000

def bill (M A:Graph)(a b:Axis)(x:Nat):Nat:=
  if on M x a then if a=b then 0 else
  (on A (step x b) a || on A x b || on A (step x a) b).toNat else 0
def hit (x X y Y z Z t T:Bool):Nat:=
  if (X && !x) then ((y && !Y)||(z && !Z)||(t && !T)).toNat else 0
theorem compare (H g:Graph)(o:allOdd H)(f:free g)(i j:Axis)(x:Nat)(hx:x∈V):
    price (union g H) up i j x ≤ four (bill (extras g H) (extras H g)) i j x:=by
  have tab:∀x X y Y z Z t T:Bool, even (X,Y,Z,T)=false →
     ¬(x=true∧z=true∧t=true∧y=true) →
     up (x||X,y||Y,z||Z,t||T)≤
       hit x X y Y z Z t T + hit y Y x X z Z t T +
       hit z Z t T x X y Y + hit t T z Z x X y Y:=by decide +kernel
  by_cases ne:i=j
  · simp [price,ne]
  have a:=tab _ _ _ _ _ _ _ _ (o x hx i j ne) (f x (List.mem_range.mp hx) i j ne)
  unfold price four bill
  simp only [ne,Ne.symm ne,if_false,twice,same,commute x j i]
  rw [commute x i j,same]
  exact a

theorem atEq {α:Type} (l:List α)(f g:α→Nat)(h:∀x∈l,f x≤g x)
    (e:total l g≤total l f)(x:α)(hx:x∈l):f x=g x:=by
  induction l with
  | nil=>simp at hx
  | cons y l ih=>
    have p:=h y (by simp)
    have q:∀z∈l,f z≤g z:=fun z hz=>h z (by simp [hz])
    have r:=totalLe _ _ _ q
    change g y+total l g≤f y+total l f at e
    rcases List.mem_cons.mp hx with b|b
    · subst x;omega
    exact ih q (by omega) b

theorem saturated (H g:Graph)(o:allOdd H)(f:free g)(gg:edgeCount g=683)
    (r:delta g H=7)(c:totalP (bill (extras g H) (extras H g))≤44)
    (i j:Axis)(x:Nat)(hx:x∈V):
    price (union g H) up i j x=four (bill (extras g H) (extras H g)) i j x:=by
  let P:=price (union g H) up
  let T:=four (bill (extras g H) (extras H g))
  have l:∀i j x,x∈V→P i j x≤T i j x:=compare _ _ o f
  have b:∀i j,total V (P i j)≤total V (T i j):=fun i j=> totalLe _ _ _ (l i j)
  have a:∀i,total axes (fun j=>total V (P i j))≤total axes (fun j=>total V (T i j)):=fun i=>totalLe _ _ _ (fun j _=>b i j)
  have u:edgeCount (union g H)=690:=by
    have v:Slack86.M g H=extras g H:=by
      funext x; unfold Slack86.M extras;cases g x<;>cases H x<;>rfl
    have t:=(portions g H).1
    rw [v,gg]at t
    unfold delta at r
    omega
  have n:totalP T≤totalP P:=by
    have z:=censusJ (union g H)
    unfold P T
    rw [times]
    omega
  have e:=atEq _ _ _ (fun i _=>a i) n i (Sites75.member i)
  have d:=atEq _ _ _ (fun j _=>b i j) (Nat.le_of_eq e.symm) j (Sites75.member j)
  exact atEq _ _ _ (l i j) (Nat.le_of_eq d.symm) x hx
#print axioms saturated
end Sweep89
