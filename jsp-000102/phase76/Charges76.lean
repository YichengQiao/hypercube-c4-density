import Pay76
namespace Charges76
open Core75 Fold75 Degree75 Sites75

theorem num (E:Lab)(x:Nat):
    let d:=atV E x
    let c:=charge d
    5≤d+c ∧ 9≤2*d+c ∧ (d+c=5→4≤d ∧ d≤5) ∧
    (2*d+c=9→d≤4) ∧ (c=0→5≤d ∧ d≤6) ∧ (d=4→c=1) ∧ (d=5→c=0):=by
  have c:=splitCount (E x)
  change atV E x+_=8 at c
  have v:∀ d:Fin 9,let x:=d.val;let c:=charge x
    5≤x+c ∧ 9≤2*x+c ∧ (x+c=5→4≤x ∧ x≤5) ∧
    (2*x+c=9→x≤4) ∧ (c=0→5≤x ∧ x≤6) ∧ (x=4→c=1) ∧ (x=5→c=0):=by decide +kernel
  exact v ⟨atV E x,by omega⟩

def q (E:Lab)(x:Nat):=charge (atV E x)
def normal (E:Lab)(x:Nat):=5≤atV E x ∧ atV E x≤6
theorem bound (E:Lab)(l:List Nat)(n:l.Nodup)(h:∀ x∈l,x∈V):total l (q E)≤Q E:=by
  let M:=fun x y=>if y=x then q E y else 0
  have e:total l (q E)=total l (fun x=>total V (M x)):=by
    apply totalCong;intro a ha
    unfold M;rw [pick V List.nodup_range,if_pos (h a ha)]
  rw [e,swapTotals];apply totalLe;intro y _
  have t: (fun x=>M x y)=(fun x=>if x=y then q E y else 0):=by
    funext x;simp [M,eq_comm]
  change total l (fun x=>M x y)≤q E y
  rw [t,pick l n y];split <;>omega
theorem clean (E:Lab)(l:List Nat)(n:l.Nodup)(h:∀ x∈l,x∈V)
    (full:Q E≤total l (q E)) (x:Nat)(hx:x∈V)(ne:x∉l) : normal E x:=by
  have w:=bound E (x::l) (by simp [ne,n]) (by
    intro a ha;rcases List.mem_cons.mp ha with t|t
    · subst a;exact hx
    · exact h a t)
  change charge (atV E x)+total l (q E)≤Q E at w
  have m:=num E x
  dsimp only at m
  exact m.2.2.2.2.1 (by omega)
theorem cleanAll (E:Lab)(z:Q E=0) (x:Nat)(hx:x∈V):normal E x:=
  clean E [] (by simp) (by simp) (by simp [z]) x hx (by simp)
end Charges76

namespace Problem76.Instance
open Core75 Fold75 Degree75 Edge76 Charges76
def tight (p:Instance):=p.W=0 ∧ Q p.E+2*p.a=6
def sharp (p:Instance)(x:Nat)(i:Axis):=p.cross x i=1 ∧ p.arms x i=p.a
def disjoint (x:Nat)(i:Axis)(y:Nat)(j:Axis):=
    x≠y ∧ x≠step y j ∧ step x i≠y ∧ step x i≠step y j
def four (x:Nat)(i:Axis)(y:Nat)(j:Axis):=[x,step x i,y,step y j]
def triple (x:Nat)(i j:Axis):=[x,step x i,step x j]
theorem legal (p:Instance)(c:p.cut x i)(d:p.cut y j):
    ∀ t∈four x i y j,t∈V:=by
  intro t a
  simp only [four,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with e|e|e|e <;>subst t
  · exact c.1
  · exact small _ _ c.1
  · exact d.1
  · exact small _ _ d.1
theorem nodup (n:disjoint x i y j):(four x i y j).Nodup:=by
  simp [four,Sites75.stepNe,n.1,n.2.1,n.2.2.1,n.2.2.2]
theorem diff (n:disjoint x i y j):slot x i≠slot y j:=by
  intro bad;rcases (points _ _ _ _ bad).2 with e|e
  · exact n.1 e
  · exact n.2.2.1 e

theorem quota (p:Instance)(c:p.cut x i)(d:p.cut y j)(n:slot x i≠slot y j)
    (min:20≤atV p.E x+atV p.E (step x i)+atV p.E y+atV p.E (step y j)+
       p.nils x i+p.nils y j+Q p.E):
    p.tight ∧ p.sharp x i ∧ p.sharp y j:=by
  have l:=p.limit
  have t:=p.sumDeg c
  have u:=p.sumDeg d
  have q:=(p.pays c).1
  have r:=(p.pays d).1
  have a:=(p.crossMark x i).1
  have b:=(p.crossMark y j).1
  have m:=p.doubleMark c d n
  unfold tight sharp
  omega

def detail (p:Instance)(x:Nat)(i:Axis) :=
    p.sharp x i ∧ p.nils x i=0 ∧
    atV p.E x+q p.E x=5 ∧ atV p.E (step x i)+q p.E (step x i)=5

theorem separated (p:Instance)(c:p.cut x i)(d:p.cut y j)(n:disjoint x i y j) :
    p.tight ∧ p.detail x i ∧ p.detail y j ∧ Q p.E=total (four x i y j) (q p.E):=by
  have a(v:Nat):5≤atV p.E v+q p.E v:=(num p.E v).1
  have f:=a x;have b:=a (step x i);have g:=a y;have e:=a (step y j)
  have q0:=bound p.E _ (nodup n) (p.legal c d)
  have expand:total (four x i y j) (q p.E)=
      q p.E x+q p.E (step x i)+q p.E y+q p.E (step y j):=by
    simp [total,four,Nat.add_assoc]
  obtain ⟨u,v,w⟩:=p.quota c d (diff n) (by omega)
  have h:=p.sumDeg c;have j1:=p.sumDeg d
  refine ⟨u,⟨v,?_⟩,⟨w,?_⟩,?_⟩ <;>unfold tight at u <;>unfold sharp at v w <;>omega
#print axioms separated
end Problem76.Instance
