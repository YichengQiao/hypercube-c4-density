import Edge76
import Shared78
namespace Trim89
open Core75 Edge76 Repair75 Shared78
set_option maxHeartbeats 1200000
def code (p:Key):=addr p.2 p.1
theorem distinct (p z:Key)(a:valid p)(b:valid z)(h:code p=code z):p=z:=by
  obtain ⟨i,x⟩:=p
  obtain ⟨j,y⟩:=z
  have c:=i.isLt
  have d:=j.isLt
  change 8*min x (step x i)+i.val=8*min y (step y j)+j.val at h
  have r:i=j:=Fin.ext (by omega)
  subst j
  have l:x=y ∨ x=step y i ∨ step x i=y ∨ step x i=step y i:=by omega
  rw [←home (i,x) a,←home (i,y) b]
  change slot x i=slot y i
  rcases l with l|l|l|l
  · rw [l]
  · rw [l,ends]
  · rw [←l,ends]
  · rw [←ends x i,l,ends]

theorem drop (g H:Graph)(f:free g)(h:edgeCount H<edgeCount g):
    ∃J,free J ∧ edgeCount J+1=edgeCount g ∧ delta J H=delta g H:=by
  have test:∃p,valid p ∧ g (code p)=true ∧ H (code p)=false:=by
    apply Classical.byContradiction
    intro t
    have u:=Edge76.le (w g) (w H) (by
      intro p hp
      change (g (code p)).toNat≤(H (code p)).toNat
      cases l:g (code p)<;>cases r:H (code p)<;>try decide
      exact False.elim (t ⟨p,hp,l,r⟩))
    rw [mass,mass] at u
    omega
  obtain ⟨p,hp,onP,offP⟩:=test
  let J:Graph:=fun x=>if x=code p then false else g x
  have subset (x:Nat)(u:J x=true):g x=true:=by unfold J at u;split at u <;>simp_all
  have d:extras J H=extras g H:=by
    funext x;unfold extras J
    by_cases t:x=code p <;>simp [t,offP]
  refine ⟨J,?_,?_,congrArg edgeCount d⟩
  · intro x hx i j ne v
    exact f x hx i j ne ⟨subset _ v.1,subset _ v.2.1,subset _ v.2.2.1,subset _ v.2.2.2⟩
  have u:=Edge76.eq (fun k=>w J k+single p 1 k) (w g) (by
    intro k hk
    change (J (code k)).toNat+single p 1 k=(g (code k)).toNat
    by_cases s:k=p
    · simp [s,J,onP,single]
    have a:code k≠code p:=fun q=>s (distinct k p hk hp q)
    simp [s,J,a,single])
  rw [plus,mass,mass,singles _ hp]at u
  exact u
theorem trim (H:Graph)(t:Nat)(h:edgeCount H≤t)(n:Nat):
  ∀g,free g→edgeCount g=t+n→∃J,free J ∧ edgeCount J=t ∧ delta J H=delta g H:=by
  induction n with
  | zero=>intro g f y;exact ⟨g,f,by omega,rfl⟩
  | succ n ih=>
    intro g f y
    obtain ⟨L,s,b,c⟩:=drop g H f (by omega)
    obtain ⟨J,z,u,v⟩:=ih L s (by omega)
    exact ⟨J,z,u,v.trans c⟩
#print axioms trim
end Trim89
