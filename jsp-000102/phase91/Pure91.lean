import Sparse91
import Find91
import Center91
namespace Pure91
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76 Matching91
set_option maxHeartbeats 1900000
theorem four (g r:Graph)(ok:free g)(k:Axis)(keep:agrees g r k)
    (odd:oddShores r k)(zero:delta g r=0)(few:delta r g≤4):edgeCount g≤682:=by
  by_cases a:delta r g≤3
  · exact Sparse91.three g r ok k keep odd (by omega)
  have n:delta r g=4:=by omega
  by_cases h:683≤edgeCount g
  ·
    have z:edgeCount (extras g r)=0:=zero
    have sub:subgraph r g:=by
      intro x hx i e
      cases t:on g x i
      · have u:w (extras g r) (slot x i)=1:=by simp [w,Edge76.get,extra,t,e]
        have q:=Edge76.le (single (slot x i) 1) (w (extras g r)) (by
          intro b _;by_cases v:b=slot x i <;>simp [single,v,u])
        rw [singles _ (good x i hx),mass,z] at q
        omega
      · rfl
    have w:=Sparse91.drop g r ok k keep odd sub zero
    have b:=Budget76.cost g r ok k keep odd
    have s:=Sectors76.entire r k odd
    dsimp only at s
    let p:=(Q (on r)+Q (fold (on r) k))/6
    have e:Q (on r)+Q (fold (on r) k)=4+6*p:=by unfold p;omega
    have u:p=2:=by omega
    obtain ⟨x,hx,t,l,j,c,y⟩:=Find91.center g r ok k keep odd sub n (by omega) (by omega) (by omega)
    exact False.elim (Center91.impossible r k odd x hx t l j c y)
  omega
theorem roles (g r:Graph)(ok:free g)(big:683≤edgeCount g)(k:Axis)
    (keep:agrees g r k)(odd:oddShores r k)(n:delta g r+delta r g≤4):
    delta r g=3 ∧ delta g r=1:=by
  have a:=Sharp76.threeDeletions g r ok big k keep odd
  by_cases b:delta g r=0
  · have t:=four g r ok k keep odd b (by omega)
    omega
  omega
#print axioms four
#print axioms roles
end Pure91
