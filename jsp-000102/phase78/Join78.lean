import Common78
namespace Join78
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
set_option maxHeartbeats 950000
set_option maxRecDepth 4900
def mass (u:Shape):=u.1.toNat+u.2.1.toNat+u.2.2.1.toNat+u.2.2.2.toNat
theorem massSum (E:Lab)(i j:Axis):census E i j mass=2*dir E i+2*dir E j:=by
  unfold census mass shape dir
  simp only [add]
  rw [repeatSum (fun x=>(E x i).toNat) j,repeatSum (fun x=>(E x j).toNat) i]
  omega
theorem low (g r:Graph)(i j:Axis)(ne:i≠j)(big:683≤edgeCount g)
    (odd:oddShores r i)(few:delta r g=3):294≤dir (on g) i+dir (on g) j:=by
  have h:=Common78.commonCost r i j ne odd
  have b:=Common78.split i j ne (dir (on g))
  have c:=Common78.split i j ne (dir (on (extras r g)))
  have z(t:Graph):total axes (dir (on t))=2*edgeCount t:=countG _
  rw [z] at b c
  have f(i:Axis):dir (on g) i≤dir (on r) i+dir (on (extras r g)) i:=by
    unfold dir;rw [←add];apply totalLe;intro x _
    rw [Budget76.extra]
    cases on g x i <;>cases on r x i <;>decide
  have m:=totalLe (common i j) _ _ (fun a _=> f a)
  rw [add]at m
  unfold delta at few
  omega
theorem diffCount (g h:Graph):total axes (dir (diff g h))=2*distance g h:=by
  have z(i:Axis):dir (diff g h) i= dir (on (extras g h)) i+dir (on (extras h g)) i:=by
    unfold dir;rw [←add];apply totalCong;intro x _
    simp only [diff,Budget76.extra];cases on g x i <;>cases on h x i <;>rfl
  rw [totalCong _ _ _ (fun a _=>z a),add]
  change totD _+totD _=_
  rw [countG,countG];unfold distance delta;omega
theorem noEven:NoEven:=by
  intro g r h i j ne sq big odd few dist evenH
  have t:=low g r i j ne big odd few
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
#print axioms noEven
end Join78
