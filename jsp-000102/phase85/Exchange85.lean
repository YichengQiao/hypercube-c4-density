import Component82
namespace Exchange85
open Core75 Fold75 Degree75 Shared78 Ledger80
set_option maxHeartbeats 850000
set_option maxRecDepth 4800

def eqPattern (P Q:Graph):=∀x∈V,∀a b:Axis,a≠b→
    even (shape (on P) a b x)=even (shape (on Q) a b x)
def apart (P R:Graph):=∀x∈V,∀a:Axis,on P x a=true→on R x a=false
def joint (P R:Graph)(n:Nat):=P n && R n
def marked (P:Graph)(a:Axis)(x:Nat):=(on P x a).toNat

theorem weight (P:Graph):Charge79.sum (marked P)=2*edgeCount P:=by
  have t:=Charge79.totalD P (xorWord P P)
  rw [Ledger80.cost]at t
  have s:Charge79.D P (xorWord P P)=marked P:=by funext a x;unfold Charge79.D;rw [Ledger80.edits];rfl
  rw [s]at t;exact t

theorem counts (P R:Graph):
    edgeCount (xorWord P R)+2*edgeCount (joint P R)=edgeCount P+edgeCount R:=by
  have test:∀u v:Bool,(u^^v).toNat+2*(u&&v).toNat=u.toNat+v.toNat:=by decide +kernel
  have q:Charge79.sum (fun a x=>marked (xorWord P R) a x+2*marked (joint P R) a x)=
         Charge79.sum (fun a x=>marked P a x+marked R a x):=by
    apply totalCong;intro a _;apply totalCong;intro x _
    exact test _ _
  simp only [Charge79.plus,Charge79.times,weight]at q
  omega

theorem noJoint (P R:Graph):edgeCount (joint P R)=0 ↔ apart P R:=by
  have h:=weight (joint P R)
  constructor
  · intro s x u a yes
    have q:=Component82.lower V (marked (joint P R) a) x u
    have w:=Component82.lower axes (fun j=>total V (marked (joint P R) j)) a (Sites75.member a)
    change total V (marked (joint P R) a)≤Charge79.sum (marked (joint P R)) at w
    have y:marked (joint P R) a x=0:=by omega
    change (on P x a && on R x a).toNat=0 at y
    cases p:on R x a <;>simp_all
  intro e
  have z:Charge79.sum (marked (joint P R))=0:=by
    have q(a:Axis)(_ : a∈axes):total V (marked (joint P R) a)=0:=by
      have w(x:Nat)(u:x∈V):marked (joint P R) a x=0:=by
        change (on P x a && on R x a).toNat=0
        cases p:on P x a
        · rfl
        simp [e _ u a p]
      rw [totalCong _ _ _ w,const,Nat.mul_zero]
    unfold Charge79.sum;rw [totalCong _ _ _ q,const,Nat.mul_zero]
  omega

theorem combine (P R:Graph)(x:Nat)(a b:Axis):
    even (shape (on (xorWord P R)) a b x)=
        !(even (shape (on P) a b x) ^^ even (shape (on R) a b x)):=by
  have h:∀p q r s t u v w:Bool,
    even (p^^t,q^^u,r^^v,s^^w)= !(even (p,q,r,s) ^^ even (t,u,v,w)):=by decide +kernel
  exact h _ _ _ _ _ _ _ _

theorem replace (g P Q R:Graph)(ho:nearest g (xorWord g (xorWord P R)))
    (sep:apart P R)(same:eqPattern P Q)(cheap:edgeCount Q≤edgeCount P):
    edgeCount Q=edgeCount P ∧ apart Q R ∧ nearest g (xorWord g (xorWord Q R)):=by
  have odd:allOdd (xorWord g (xorWord Q R)):=by
    apply (Ledger80.parity g _).mpr
    have t:represents g (xorWord P R):=(Ledger80.parity g _).mp ho.1
    intro x u a b ne
    rw [t _ u _ _ ne,combine,combine,same _ u _ _ ne]
  have q:=ho.2 _ odd
  have c:=counts Q R
  have d:=counts P R
  have j:edgeCount (joint P R)=0:=(noJoint _ _).mpr sep
  rw [Ledger80.cost,Ledger80.cost]at q
  refine ⟨by omega,(noJoint _ _).mp (by omega),odd,?_⟩
  intro J e
  have t:=ho.2 J e
  rw [Ledger80.cost] at t ⊢
  omega
def neighbor (W:Graph)(x:Nat)(a:Axis):=∃b:Axis,a≠b ∧
   (on W x b=true ∨ on W (step x a) b=true ∨ on W (step x b) a=true)
def notAlone (g:Graph):=∀W,nearest g (xorWord g W)→
   ∀x∈V,∀a:Axis,on W x a=true→Defect80.incident g a x=7→neighbor W x a

theorem intersection (g P R:Graph)(ho:nearest g (xorWord g (xorWord P R)))
    (sep:apart P R)(na:notAlone g)(x:Nat)(hx:x∈V)(a:Axis)
    (onR:on R x a=true)(zero:Defect80.incident g a x=7)(iso:¬neighbor R x a):
    ∀Q,eqPattern P Q→edgeCount Q≤edgeCount P→on Q x a=false ∧ neighbor Q x a:=by
  intro Q same size
  obtain ⟨_,d,h⟩:=replace _ _ _ _ ho sep same size
  have no:on Q x a=false:=by
    have t:=d _ hx a
    cases e:on Q x a <;>simp_all
  refine ⟨no,?_⟩
  have r:on (xorWord Q R) x a=true:=by change (on Q x a ^^ on R x a)=true;simp [no,onR]
  obtain ⟨b,w,j⟩:=na _ h x hx a r zero
  have lift(y:Nat)(i:Axis)(hy:on (xorWord Q R) y i=true)
      (m:on R y i=true→neighbor R x a):on Q y i=true:=by
    have p:on R y i=false:=by cases t:on R y i <;>simp_all
    change (on Q y i ^^ on R y i)=true at hy
    simpa [p] using hy
  refine ⟨b,w,?_⟩
  rcases j with t|t|t
  · exact Or.inl (lift _ _ t (fun u=>⟨b,w,Or.inl u⟩))
  · exact Or.inr (Or.inl (lift _ _ t (fun u=>⟨b,w,Or.inr (Or.inl u)⟩)))
  exact Or.inr (Or.inr (lift _ _ t (fun u=>⟨b,w,Or.inr (Or.inr u)⟩)))
#print axioms intersection
#print axioms replace
end Exchange85
