import Charges76
namespace Problem76.Instance
open Core75 Fold75 Degree75 Repair75 Edge76 Budget76 Balance75 Bound75
set_option maxHeartbeats 1900000
set_option maxRecDepth 5600

def R (p : Instance):=on (extras p.g p.r)
def short (p:Instance) (i:Axis) (x:Nat):=
   let z:=shape p.E p.k i x
   if i=p.k then 0 else twin z+(p.R x i).toNat+(p.R (step x p.k) i).toNat-solid z

theorem ledger (p:Instance)(i:Axis)(ik:i≠p.k)(x:Nat)(hx:x∈V):
    p.short i x+solid (shape p.E p.k i x)=
       twin (shape p.E p.k i x)+(p.R x i).toNat+(p.R (step x p.k) i).toNat:=by
  have z:=noSolid p.g p.sq p.k i (Ne.symm ik) x hx
  unfold shape at z
  rw [←p.keep x hx,←p.keep _ (small x i hx)]at z
  have f:∀ u v a b c d:Bool,solid (u,v,a,b)=0 →
     solid (u,v,c,d)≤(c&& !a).toNat+(d&& !b).toNat:=by decide +kernel
  have ok:solid (shape p.E p.k i x)≤(p.R x i).toNat+(p.R (step x p.k) i).toNat:=f _ _ _ _ _ _ z
  simp only [short,if_neg ik]
  omega
theorem repeatShort (p:Instance)(i:Axis)(x:Nat):p.short i (step x p.k)=p.short i x:=by
  have a:p.E (step (step x p.k) i) p.k=p.E (step x i) p.k:=by rw [commute];exact same _ _ _
  have b:p.E (step x p.k) p.k=p.E x p.k:=same _ _ _
  have t:∀u v a b:Bool,twin (u,v,b,a)=twin (u,v,a,b) ∧
      solid (u,v,b,a)=solid (u,v,a,b):=by decide +kernel
  simp only [short,shape,twice,a,b]
  by_cases c:i=p.k
  · simp [c]
  simp only [if_neg c]
  obtain ⟨f,g⟩:=t (p.E x p.k) (p.E (step x i) p.k) (p.E x i) (p.E (step x p.k) i)
  rw [f,g]
  omega

def remaining (p:Instance)(i:Axis):=total V (p.short i)
theorem amount (p:Instance):
    2*total axes p.remaining+verFaces p.E p.k solid ≤verFaces p.E p.k twin+8*p.a:=by
  have z(i:Axis)(ne:i≠p.k):p.remaining i+census p.E p.k i solid=
       census p.E p.k i twin+2*dir p.R i:=by
    have m:=totalCong V _ _ (p.ledger i ne)
    simp only [add]at m
    rw [repeatSum (fun x=>(p.R x i).toNat) p.k]at m
    change p.remaining i+census p.E p.k i solid=census p.E p.k i twin+dir p.R i+dir p.R i at m
    omega
  have x(a b:Axis):
      ver p.k p.remaining a b+vf p.E p.k solid a b=
        vf p.E p.k twin a b+2*ver p.k (dir p.R) a b:=by
    by_cases u:a=p.k <;>by_cases v:b=p.k <;>simp [vf,ver,u,v,z]
  have t:=congrArg box (funext fun a=>funext (x a))
  simp only [Balance75.plus,times]at t
  change box (ver p.k p.remaining)+verFaces p.E p.k solid=
      verFaces p.E p.k twin+2*box (ver p.k (dir p.R)) at t
  have h:=verCount p.remaining p.k
  have zero:p.remaining p.k=0:=by
    have q:p.short p.k=(fun _=>0):=by funext b;simp [short]
    simp [remaining,q,const]
  have u:=verCount (dir p.R) p.k
  have v:total axes (dir p.R)=2*p.a:=countG _
  omega

theorem zero (p:Instance)(h:p.tight)(i:Axis)(x:Nat)(hx:x∈V):p.short i x=0:=by
  have w:=p.amount
  have l:=p.limit
  have e:=identity p.r p.k
  have m:=oddFold p.r p.k p.odd
  have sz:=difference p.g p.r
  have b:=p.large
  have t:=p.two
  have j:=Sites75.one axes Sites75.nodup i (Sites75.member i) p.remaining
  have n:=Sites75.pair V List.nodup_range x (step x p.k) hx (small _ _ hx)
     (Sites75.stepNe _ _) (p.short i)
  rw [p.repeatShort]at n
  change _+_≤p.remaining i at n
  unfold tight at h
  dsimp only [F,E,a]at *
  omega

theorem exactVertical (p:Instance)(h:p.tight)(i:Axis)(ik:i≠p.k)(x:Nat)(hx:x∈V):
    twin (shape p.E p.k i x)=0 ∧
     solid (shape p.E p.k i x)=(p.R x i).toNat+(p.R (step x p.k) i).toNat:=by
  have v:=p.ledger i ik x hx
  rw [p.zero h i x hx]at v
  have q:∀ u v a b:Bool,twin (u,v,a,b)≤solid (u,v,a,b) → twin (u,v,a,b)=0:=by decide +kernel
  have b:twin (shape p.E p.k i x)=0:=q _ _ _ _ (show twin (shape p.E p.k i x)≤solid (shape p.E p.k i x) by omega)
  omega
theorem full (p:Instance)(h:p.tight)(x:Nat)(hx:x∈V)(i:Axis)
    (q:p.buy (slot x i)):solid (shape p.E p.k i x)=1:=by
  have t:p.R x i=true:=(get _ _ _).symm.trans q.2
  have ik:i≠p.k:=by
    intro e;subst i
    simp [R,extra,p.keep x hx]at t
  have c:∀ a b d e:Bool,solid (a,b,d,e)≤1:=by decide +kernel
  have d:solid (shape p.E p.k i x)≤1:=c _ _ _ _
  have r:=(p.exactVertical h i ik x hx).2
  rw [t]at r
  change _=1+_ at r
  omega

theorem paidTT (p:Instance)(h:p.tight)(e:Key)(t:p.buy e):TT p.r p.k e=true:=by
  have a:=p.full h e.2 (site _ t.1) e.1 (by rw [home _ t.1];exact t)
  have m:∀ u v a b:Bool,solid (u,v,a,b)=1 → (u&&v)=true:=by decide +kernel
  exact m _ _ _ _ a

theorem losses (p:Instance)(h:p.tight)(x:Nat)(hx:x∈V)(t:p.E x p.k=true):
    atV p.F x+atV p.F (step x p.k)+2*atV p.R x ≤atV p.E x+atV p.E (step x p.k):=by
  have l(i:Axis): (p.F x i).toNat+(p.F (step x p.k) i).toNat+2*(p.R x i).toNat ≤
       (p.E x i).toNat+(p.E (step x p.k) i).toNat:=by
    by_cases ne:i=p.k
    · subst i;simp [F,fold,R,extra,p.keep x hx]
    have a:p.E (step (step x p.k) i) p.k=p.E (step x i) p.k:=by rw [commute];exact same _ _ _
    have b:p.E (step x p.k) p.k=true:=(same _ _ _).trans t
    have u:=p.exactVertical h i ne x hx
    simp only [shape,t]at u
    simp only [F,fold,if_neg ne,t,a,b]
    have w:∀ v c d f g:Bool, twin (true,v,c,d)=0 ∧ solid (true,v,c,d)=f.toNat+g.toNat →
      (if true=v then !c else c).toNat+(if true=v then !d else d).toNat+2*f.toNat≤c.toNat+d.toNat:=by decide +kernel
    exact w _ _ _ _ _ u
  have u:=totalLe axes _ _ (fun i _=>l i)
  simp only [add,scale]at u
  exact u

#print axioms exactVertical
#print axioms losses
end Problem76.Instance
