import Pure92
import Tight92
import Fee92
namespace Cases92
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76
set_option maxHeartbeats 1200000
def menu (m a F q p y u v B:Nat):Prop:=
   ((m=3 ∧ a=1 ∧ 2≤F ∧ F≤3) ∨ (m=3 ∧ a=2 ∧ 4≤F ∧ F≤6) ∨
    (m=4 ∧ a=1 ∧ 2≤F ∧ F≤4)) ∧
   q+p+2*(u+y+a+v)+2=4*m ∧ q≤4+6*p ∧ 3*m+B≤q+y+F ∧ B≤2 ∧ v≤1
theorem scalar (m a F q p y u v B n:Nat)(a0:1≤a)(m0:3≤m)(few:a+m≤5)
    (f:F≤m*a)(t:q≤4+6*p)(e:4*n+q+p+2*(u+y+a+v)=2730+4*m)
    (h:3*m+B≤q+y+F)(w:n≥683):
    n=683 ∧ menu m a F q p y u v B:=by
  have z:(m=3 ∧ a=1) ∨ (m=3 ∧ a=2) ∨ (m=4 ∧ a=1):=by omega
  unfold menu
  rcases z with z|z|z <;>obtain ⟨rfl,rfl⟩:=z <;>omega
def eligible (g r:Graph)(k:Axis):Prop:=
    menu (delta r g) (delta g r) (horFaces (on (Mix91.union g r)) k solid/8)
      (Q (on r)) ((Q (on r)+Q (fold (on r) k))/6) (Mix91.Y g r k)
      (sum (uncharged g r k)) (verFaces (on g) k twin/8) (Q (on (Mix91.union g r)))
theorem classify (g r:Graph)(f:free g)(n:683≤edgeCount g)(k:Axis)
    (b:agrees g r k)(o:oddShores r k)(l:delta g r+delta r g≤5):
    edgeCount g=683 ∧ eligible g r k:=by
  have m:=Sharp76.threeDeletions g r f n k b o
  have a:1≤delta g r:=by
    by_cases p:delta g r=0
    · have t:=Pure92.five g r f k b o p (by omega)
      omega
    omega
  have h:=Tight92.exactCost g r f k b o
  have u:=Fee92.cap g r k f o
  rw [Nat.mul_assoc] at u
  have j:=Sectors76.entire r k o
  have v:=Mix91.ledger g r k b o
  unfold eligible Mix91.Y
  dsimp only [Mix91.Y,waste] at h j v
  exact scalar _ _ _ _ _ _ _ _ _ _ a m l (by omega) (by omega) (by omega) (by omega) n
theorem upper (g r:Graph)(f:free g)(k:Axis)(b:agrees g r k)(o:oddShores r k)
    (l:delta g r+delta r g≤5)
    (x:edgeCount g=683→eligible g r k→False):edgeCount g≤682:=by
  by_cases n:683≤edgeCount g
  · obtain ⟨a,h⟩:=classify _ _ f n k b o l
    exact False.elim (x a h)
  omega
#print axioms classify
#print axioms upper
end Cases92
