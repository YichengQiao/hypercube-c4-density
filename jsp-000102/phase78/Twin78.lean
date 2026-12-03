import Unique78
import Six78
import Profile78
namespace Twin78
open Shared78 Core75 Degree75 Fold75 Repair75 Bound75 PairBase78 Join78
set_option maxHeartbeats 720000
set_option maxRecDepth 4300
theorem trim:ShrinkN 26:=by
  intro i j ne f h
  obtain ⟨t,k,_,q⟩:=Shrink78.general i j ne f h
  exact ⟨t,k,q⟩
theorem excludeEven:NoEvenN 26:=by
  intro g h i j ne sq big odd dist evenH
  have c:=Six78.cap h i j ne odd
  have part:=Common78.split i j ne (dir (on g))
  have z:total axes (dir (on g))=2*edgeCount g:=countG g
  have cmp(k:Axis):dir (on g) k≤dir (on h) k+dir (diff g h) k:=by
    unfold dir;rw [←add];apply totalLe;intro x _
    unfold diff;cases on g x k <;>cases on h x k <;>decide
  have d:=totalLe (common i j) _ _ (fun k _=>cmp k)
  rw [add] at d
  have key:∀a b c d u v w z:Bool,solid (a,b,c,d)=0 → even (u,v,w,z)=true →
      mass (a,b,c,d)≤2+mass (a^^u,b^^v,c^^w,d^^z):=by decide +kernel
  have p(x:Nat)(hx:x∈V):mass (shape (on g) i j x)≤2+mass (shape (diff g h) i j x):=
      key _ _ _ _ _ _ _ _ (noSolid g sq i j ne x hx) (evenH x hx)
  have u:=totalLe _ _ _ p
  simp only [add,const,vLen]at u
  change census (on g) i j mass≤256*2+census (diff g h) i j mass at u
  rw [massSum,massSum]at u
  have e:=Common78.split i j ne (dir (diff g h))
  rw [diffCount]at e
  omega

theorem stitch (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (upper:distance g r+distance g s≤26):
    ∃h,allOdd h ∧ distance g h+min 2 (more g r s i j)≤distance g r+distance g s:=
  paired 26 trim excludeEven g r s sq big i j ne u v upper
theorem pair (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j):
    min 27 (tau+min 2 (minority g i j)) ≤ distance g r+distance g s:=
  PairBase78.pair 26 trim excludeEven g r s sq big tau prior i j ne u v
theorem light (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (prior:∀h,allOdd h → 15≤distance g h)
    (k i j:Axis)(A:isA g k)(ne:i≠j)(ik:i≠k)(jk:j≠k)(u:oddShores r i)(v:oddShores s j):
    16 ≤ distance g r+distance g s:=
  PairBase78.light 26 trim excludeEven (by decide) g r s sq big prior k i j A ne ik jk u v
theorem equality (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (eq:distance g r+distance g s=tau)(bound:tau≤26):
    part (common i j) (diff g r)=0 ∧ part (common i j) (diff g s)=0 ∧
      ∃h,allOdd h ∧ distance g h=tau:=
  PairBase78.equality 26 trim excludeEven g r s sq big tau prior i j ne u v eq bound
#print axioms stitch
#print axioms pair
#print axioms light
#print axioms equality
end Twin78
