import Budget76
namespace Problem76
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

set_option genInjectivity false in
structure Instance where
  g : Graph
  r : Graph
  k : Axis
  sq : free g
  large : 683≤edgeCount g
  keep : agrees g r k
  odd : oddShores r k
  two : delta r g=2

namespace Instance
def E (p:Instance):=on p.r
def F (p:Instance):=fold p.E p.k
def fee (p:Instance)(x:Nat):=charge (atV p.E x)
def a (p:Instance):=delta p.g p.r
def W (p:Instance):=waste p.g p.r p.k
def cut (p:Instance) (x:Nat) (i:Axis):=
  x∈V ∧ i≠p.k ∧ on p.g x i=true ∧ p.E x i=false
def buy (p:Instance) (e:Key):=valid e ∧ value (extras p.g p.r) e=true
def mark (p:Instance) (x:Nat) (i:Axis):=(TT p.r p.k (slot x i)).toNat

theorem limit (p:Instance):12*p.a+7*Q p.E+Q p.F+12*p.W ≤40:=by
  have q:=Budget76.cost p.g p.r p.sq p.k p.keep p.odd
  have n:=p.two
  have l:=p.large
  simp only [a,F,E,W]
  omega

theorem reverse (p:Instance) (c:p.cut x i): p.cut (step x i) i:=
  ⟨small x i c.1,c.2.1,(same _ _ _).trans c.2.2.1,(same _ _ _).trans c.2.2.2⟩
theorem debit (p:Instance) (c:p.cut x i):
    yes p.r p.k (extras p.r p.g) (slot x i)=p.mark x i:=by
  have n:on p.r x i=false:=c.2.2.2
  simp [yes,get,extra,c.2.2.1,n,mark]

theorem twoCuts (p:Instance):
    ∃ x i y j,p.cut x i ∧ p.cut y j ∧ slot x i≠slot y j:=by
  obtain ⟨x,h,i,a,b,c⟩:=Sites75.source p.g p.r p.k p.keep (by rw [p.two];decide)
  obtain ⟨z,v,t,u⟩:=second (extras p.r p.g) (slot x i) (good _ _ h)
    (show 2≤delta p.r p.g by rw [p.two];decide)
  change (on p.g z.2 z.1 && !on p.r z.2 z.1)=true at u
  have q:on p.g z.2 z.1=true ∧ p.E z.2 z.1=false:=by simpa [E] using u
  have m:z.1≠p.k:=by
    intro f
    rw [f,p.keep _ (site z v)] at u
    cases e:on p.g z.2 p.k <;>simp [e] at u
  exact ⟨x,i,z.2,z.1,⟨h,a,b,c⟩,⟨site z v,m,q⟩,by rw [home z v];exact Ne.symm t⟩

theorem doubleMark (p:Instance) (b:p.cut x i) (c:p.cut y j)(ne:slot x i≠slot y j):
    p.mark x i+p.mark y j≤p.W:=by
  have z:=pair _ _ (good _ _ b.1) (good _ _ c.1) ne (yes p.r p.k (extras p.r p.g))
  rw [p.debit b,p.debit c]at z
  unfold W waste;omega

def overlap (p:Instance)(x:Nat)(i b:Axis):=
   b≠i ∧ b≠p.k ∧ p.E x b=true ∧ p.E (step x i) b=true
instance (p:Instance) (x i b):Decidable (p.overlap x i b):=by unfold overlap;infer_instance
def hit (p:Instance)(x:Nat)(i b:Axis):= if p.overlap x i b then 1 else 0
def hole (p:Instance)(x:Nat)(i b:Axis):=if b≠i ∧ b≠p.k ∧
  p.E x b=false ∧ p.E (step x i) b=false then 1 else 0
def arms (p:Instance)(x:Nat)(i:Axis):=total axes (p.hit x i)
def nils (p:Instance)(x:Nat)(i:Axis):=total axes (p.hole x i)
def cross (p:Instance)(x:Nat)(i:Axis):= (p.E x p.k).toNat+(p.E (step x i) p.k).toNat
theorem sumDeg (p:Instance) (c:p.cut x i) :
    atV p.E x+atV p.E (step x i)+p.nils x i=6+p.arms x i+p.cross x i:=by
  have q(b:Axis):(p.E x b).toNat+(p.E (step x i) b).toNat+p.hole x i b+
      (if b=i then 1 else 0)+(if b=p.k then 1 else 0)=
      1+p.hit x i b+(if b=p.k then p.cross x i else 0):=by
    by_cases t:b=i
    · subst b;simp [hit,hole,overlap,c.2.2.2,(p.reverse c).2.2.2,c.2.1]
    by_cases s:b=p.k
    · subst b;simp [hit,hole,overlap,t,cross];omega
    cases h:p.E x b <;>cases e:p.E (step x i) b <;>simp [hit,hole,overlap,s,t,h,e]
  have m:=totalCong axes _ _ (fun b _=>q b)
  simp only [add,const,axLen,pick axes Sites75.nodup,if_pos (Sites75.member _)]at m
  change atV p.E x+atV p.E (step x i)+p.nils x i+1+1=8+p.arms x i+p.cross x i at m
  omega

theorem crossMark (p:Instance)(x:Nat)(i:Axis):
    p.cross x i≤1+p.mark x i ∧ p.mark x i≤1:=by
  unfold cross mark E
  rw [tt];cases on p.r x p.k <;>cases on p.r (step x i) p.k <;>decide
end Instance
end Problem76
