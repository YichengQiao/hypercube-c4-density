import Pop92
import Three92
namespace Pure92
open Core75 Fold75 Degree75 Bound75 Repair75 Sites75 Sectors76 Matching91 Price92
theorem two (M:Graph)(q:half true (internal M)=2)(t:∀x∈V,deg M x≤2):
    ∃x∈V,∃y∈V,x≠y ∧ label x=label y ∧ deg M x=2 ∧ deg M y=2:=by
  let f:=fun y=>if label y=true then internal M y else 0
  have eq:total V f=2:=q
  have j(z:Nat):∃y∈V,y≠z ∧ label y=true ∧ deg M y=2:=by
    apply Classical.byContradiction; intro h
    have point(y:Nat)(hy:y∈V):f y≤if y=z then 1 else 0:=by
      by_cases a:label y=true
      · by_cases c:2≤deg M y
        · have k:=t y hy
          have e:y=z:=by
            apply Classical.byContradiction;intro n
            exact h ⟨y,hy,n,a,by omega⟩
          simp only [f,internal,if_pos a,if_pos c,if_pos e,Nat.le_refl]
        simp [f,internal,c]
      simp [f,a]
    have v:=totalLe V _ _ point
    rw [eq,pick V List.nodup_range] at v
    split at v <;>omega
  obtain ⟨x,hx,_,a,b⟩:=j 0
  obtain ⟨y,hy,n,c,d⟩:=j x
  exact ⟨x,hx,y,hy,Ne.symm n,a.trans c.symm,b,d⟩

open Balance75 Edge76 Budget76
theorem five (g r:Graph)(ok:free g)(k:Axis)(keep:agrees g r k)
    (odd:oddShores r k)(zero:delta g r=0)(few:delta r g≤5):edgeCount g≤682:=by
  by_cases a:delta r g≤4
  · exact Pure91.four g r ok k keep odd zero a
  have n:delta r g=5:=by omega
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
    obtain ⟨i,b⟩:=Pop92.tight g r ok h k keep odd sub zero n
    have cap:∀x∈V,deg (extras r g) x≤2:=fun x hx=>(b x hx).1
    obtain ⟨x,hx,y,hy,v,e,w,u⟩:=two _ i cap
    exact False.elim (Three92.impossible g r k n cap hx hy v e ((b x hx).2 w) ((b y hy).2 u))
  omega
#print axioms five
end Pure92
