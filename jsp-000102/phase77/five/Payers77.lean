import Budget76
namespace Payers77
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
  three : delta r g=3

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

theorem limit (p:Instance):12*p.a+7*Q p.E+Q p.F+12*p.W ≤64:=by
  have q:=Budget76.cost p.g p.r p.sq p.k p.keep p.odd
  have n:=p.three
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
  obtain ⟨x,h,i,a,b,c⟩:=Sites75.source p.g p.r p.k p.keep (by rw [p.three];decide)
  obtain ⟨z,v,t,u⟩:=second (extras p.r p.g) (slot x i) (good _ _ h)
    (show 2≤delta p.r p.g by rw [p.three];decide)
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
end Payers77



namespace Payers77.Instance
open Core75 Fold75 Degree75 Repair75 Edge76 Budget76
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def target (x:Nat)(i j:Axis)(e:Key) :=
  e=slot x j ∨ e=slot (step x i) j ∨ e=slot (step x j) i
theorem tag (x:Nat)(i j l:Axis)(e:Key)(ji:j≠i)(li:l≠i)
    (u:target x i j e)(v:target x i l e):j=l:=by
  have back (q:slot (step x j) i=slot (step x l) i):j=l:=by
    obtain ⟨_,z|z⟩:=points _ _ _ _ q
    · exact Sites75.inject _ _ _ z
    · have h:=congrArg (fun t=>t.testBit i.val) z
      simp only [bit,Edge76.stay x j i ji,Edge76.stay x l i li] at h
      cases p:x.testBit i.val <;>simp [p] at h
  rcases u with u|u|u <;>rcases v with v|v|v
  all_goals first
   | exact back (u.symm.trans v)
   | have q:=congrArg Prod.fst (u.symm.trans v);simp only [slot] at q;first | exact q | exact (ji q).elim | exact (li q.symm).elim

theorem forces (p:Instance)(c:p.cut x i)(u:p.overlap x i b):p.E (step x b) i=true:=by
  have a:=p.odd x (List.mem_range.mp c.1) i b (Ne.symm u.1) c.2.1 u.2.1
  change even (p.E x i,p.E (step x b) i,p.E x b,p.E (step x i) b)=false at a
  cases z:p.E (step x b) i <;>simp [even,u.2.2.1,u.2.2.2,z,c.2.2.2] at *

def payer (p:Instance)(x:Nat)(i b:Axis):Key:=
  if on p.g x b=false then slot x b else
  if on p.g (step x i) b=false then slot (step x i) b else slot (step x b) i

theorem aimed (p:Instance)(x:Nat)(i b:Axis):target x i b (p.payer x i b):=by
  unfold payer target
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem buys (p:Instance)(c:p.cut x i)(u:p.overlap x i b):p.buy (p.payer x i b):=by
  have go (t:Nat)(ht:t∈V)(d:Axis)(v:p.E t d=true)(no:on p.g t d=false):
      p.buy (slot t d):=by
    refine ⟨good _ _ ht,?_⟩
    change on p.r t d=true at v
    simp [get,extra,no,v]
  unfold payer
  split
  · exact go _ c.1 _ u.2.2.1 (by assumption)
  split
  · exact go _ (small _ _ c.1) _ u.2.2.2 (by assumption)
  · refine go _ (small _ _ c.1) _ (p.forces c u) ?_
    have t:=p.sq x (List.mem_range.mp c.1) i b (Ne.symm u.1)
    cases z:on p.g (step x b) i <;>simp_all [c.2.2.1]

def paid (p:Instance)(x:Nat)(i:Axis)(e:Key):=
   ∃b,p.overlap x i b ∧ e=p.payer x i b
def tally (p:Instance)(x:Nat)(i:Axis)(e:Key):=
   total axes (fun b=>single (p.payer x i b) (p.hit x i b) e)

theorem absent (p:Instance)(h:¬p.paid x i e):p.tally x i e=0:=by
  have z(b:Axis):single (p.payer x i b) (p.hit x i b) e=0:=by
    by_cases a:p.overlap x i b
    · have t:e≠p.payer x i b:=fun r=>h ⟨b,a,r⟩
      simp [single,t]
    · simp [single,hit,a]
  simp [tally,z,const]

theorem once (p:Instance)(h:p.paid x i e):p.tally x i e=1:=by
  obtain ⟨b,a,q⟩:=h
  have z(j:Axis):single (p.payer x i j) (p.hit x i j) e=if j=b then 1 else 0:=by
    by_cases s:j=b
    · subst j;simp [single,hit,a,q]
    by_cases u:p.overlap x i j
    · have t:e≠p.payer x i j:=fun r=>s (tag x i j b e u.1 a.1
           (by rw [r];exact p.aimed _ _ _) (by rw [q];exact p.aimed _ _ _))
      simp [single,t,s]
    · simp [single,s,hit,u]
  unfold tally
  simp only [z]
  rw [pick axes Sites75.nodup,if_pos (Sites75.member b)]

theorem flow (p:Instance)(c:p.cut x i):sum (p.tally x i)=p.arms x i:=by
  have z (j:Axis):sum (single (p.payer x i j) (p.hit x i j))=p.hit x i j:=by
    by_cases u:p.overlap x i j
    · exact singles _ (p.buys c u).1 _
    · simp [hit,u,single,sum,const]
  have sw (f:Axis→Key→Nat) : sum (fun t=>total axes fun j=>f j t)=total axes (fun j=>sum (f j)):=by
    unfold sum
    have k (b:Axis):total (lower b) (fun x=>total axes fun j=>f j (b,x))=
        total axes (fun j=>total (lower b) fun x=>f j (b,x)):=swapTotals _ _ _
    simp only [k];rw [swapTotals]
  unfold tally arms
  rw [sw]
  exact totalCong _ _ _ (fun j _=>z j)

theorem pays (p:Instance)(c:p.cut x i):p.arms x i≤p.a ∧
    (p.arms x i=p.a → ∀ e,p.buy e→p.paid x i e):=by
  let f:=w (extras p.g p.r)
  have v:sum f=p.a:=rfl
  have cover (e:Key)(_:valid e):p.tally x i e≤f e:=by
    by_cases h:p.paid x i e
    · rw [p.once h]
      obtain ⟨b,u,q⟩:=h
      have z: value (extras p.g p.r) e=true:=by rw [q];exact (p.buys c u).2
      simp [f,w,z]
    · rw [p.absent h];omega
  have h:=le _ _ cover
  rw [v,p.flow c] at h
  refine ⟨h,?_⟩
  intro u e b
  by_cases hit:p.paid x i e
  · exact hit
  have t:=le (fun z=>p.tally x i z+single e 1 z) f (by
    intro z hz;by_cases m:z=e
    · subst z;simp [p.absent hit,single,f,w,b.2]
    · simpa only [single,if_neg m,Nat.add_zero] using cover z hz)
  rw [Edge76.plus,singles e b.1,p.flow c,v,u] at t
  omega

end Payers77.Instance


namespace Payers77.Instance
open Core75 Fold75 Degree75 Repair75 Edge76 Budget76
theorem meetNils (p : Instance) (u : p.cut x i) (v : p.cut x j) (ne : i ≠ j) :
    1 ≤ p.nils x i + p.nils x j := by
  have q := p.odd x (List.mem_range.mp u.1) i j ne u.2.1 v.2.1
  change even (shape p.E i j x) = false at q
  have s := Sites75.one axes Sites75.nodup j (Sites75.member j) (p.hole x i)
  have t := Sites75.one axes Sites75.nodup i (Sites75.member i) (p.hole x j)
  change p.hole x i j ≤ p.nils x i at s
  change p.hole x j i ≤ p.nils x j at t
  have r : p.hole x i j + p.hole x j i = 1 := by
    cases a : p.E (step x i) j <;> cases b : p.E (step x j) i <;>
      simp [Instance.hole, shape, even, a, b, ne, Ne.symm ne, u.2.1, v.2.1,
        u.2.2.2,v.2.2.2] at q ⊢
  omega


theorem third (p:Instance)(c:p.cut x i)(d:p.cut y j):
    ∃ z a,p.cut z a ∧ slot x i≠slot z a ∧ slot y j≠slot z a:=by
  apply Classical.byContradiction;intro no
  have v:=le (w (extras p.r p.g)) (fun e=>single (slot x i) 1 e+single (slot y j) 1 e) (by
    intro e he
    cases t:value (extras p.r p.g) e
    · simp [w,t]
    by_cases s:e=slot x i
    · unfold single w;dsimp only;rw [if_pos s,t,Bool.toNat_true];omega
    by_cases u:e=slot y j
    · unfold single w;dsimp only;rw [if_pos u,t,Bool.toNat_true];omega
    have q:on p.g e.2 e.1=true ∧ p.E e.2 e.1=false:=by
      change (on p.g e.2 e.1 && !on p.r e.2 e.1)=true at t
      simpa [E] using t
    have a:e.1≠p.k:=by
      intro f;rw [f] at q
      have h:=p.keep _ (site e he);simp [E,h,q.1] at q
    exact (no ⟨e.2,e.1,⟨site _ he,a,q⟩,by rw [home _ he];exact Ne.symm s,
      by rw [home _ he];exact Ne.symm u⟩).elim)
  rw [mass,Edge76.plus,singles _ (good _ _ c.1),singles _ (good _ _ d.1)] at v
  change delta p.r p.g≤2 at v
  have t:=p.three;omega

theorem buyPaid (p:Instance)(c:p.cut x i)(h:p.paid x i e):p.buy e:=by
  obtain ⟨b,t,rfl⟩:=h;exact p.buys c t

theorem overlapCost (p:Instance)(c:p.cut x i)(d:p.cut y j)(f:Key→Nat)
    (bd:∀ e,p.paid x i e→p.paid y j e→1≤f e):
    p.arms x i+p.arms y j≤p.a+sum f:=by
  have h:=le (fun e=>p.tally x i e+p.tally y j e) (fun e=>w (extras p.g p.r) e+f e) (by
    intro e _
    by_cases u:p.paid x i e <;>by_cases v:p.paid y j e
    · have m:=bd e u v
      simp only [p.once u,p.once v,w,(p.buyPaid c u).2,Bool.toNat_true];omega
    · simp [p.once u,p.absent v,w,(p.buyPaid c u).2]
    · simp [p.absent u,p.once v,w,(p.buyPaid d v).2]
    · simp [p.absent u,p.absent v])
  rw [plus,plus,p.flow c,p.flow d,mass] at h
  exact h

theorem common (p:Instance)(c:p.cut x i)(d:p.cut y j)(bd:p.a<p.arms x i+p.arms y j):
    ∃ e,p.paid x i e∧p.paid y j e:=by
  apply Classical.byContradiction;intro no
  have v:=p.overlapCost c d (fun _=>0) (fun e h t=>(no ⟨e,h,t⟩).elim)
  simp [sum,const] at v;omega

theorem couple (p:Instance)(c:p.cut x i)(d:p.cut y j)(bd:p.a+1<p.arms x i+p.arms y j):
    ∃ e f,e≠f ∧ p.paid x i e ∧ p.paid y j e ∧ p.paid x i f ∧ p.paid y j f:=by
  obtain ⟨e,h,t⟩:=p.common c d (by omega)
  apply Classical.byContradiction;intro no
  have v:=p.overlapCost c d (single e 1) (by
    intro f a b;by_cases eq:e=f
    · simp [single,eq]
    · exact (no ⟨e,f,eq,h,t,a,b⟩).elim)
  rw [singles e (p.buyPaid c h).1] at v;omega

theorem zeroBuy (p:Instance)(z:p.W=0)(h:p.buy e):TT p.r p.k e=true:=by
  cases t:TT p.r p.k e
  · have u:=le (single e 1) (uncharged p.g p.r p.k) (by
      intro f _;by_cases eq:f=e <;>simp [single,uncharged,eq,t,h.2])
    rw [singles _ h.1] at u
    unfold W waste at z;omega
  · rfl
theorem smallCross (p:Instance)(z:p.W=0)(c:p.cut x i):p.cross x i≤1:=by
  obtain ⟨y,j,d,ne,_⟩:=p.third c c
  have l:=p.doubleMark c d ne
  have t:=p.crossMark x i
  omega
theorem orient (p:Instance)(c:p.cut x i)(t:p.cross x i=1):
    ∃ y,p.cut y i ∧ slot y i=slot x i ∧ p.E y p.k=true ∧ p.E (step y i) p.k=false:=by
  unfold cross at t
  cases u:p.E x p.k <;>cases v:p.E (step x i) p.k <;>simp [u,v] at t
  · exact ⟨_,p.reverse c,ends _ _,v,by rw [twice];exact u⟩
  · exact ⟨x,c,rfl,u,v⟩
end Payers77.Instance

