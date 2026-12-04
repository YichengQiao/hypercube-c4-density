import Mix91
namespace Nil92
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76 Matching91 Mix91
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

def nn (r:Graph) (k:Axis) (q:Graph) (e:Key):Nat:=
  ((!on r e.2 k && !on r (step e.2 e.1) k) && value q e).toNat

/-- The removed edges at whose two endpoints the crossing edges are absent. -/
def N (g r:Graph)(k:Axis):=sum (nn r k (extras r g))

theorem atSlot (r:Graph)(k:Axis)(q:Graph)(x:Nat)(i:Axis):
    nn r k q (slot x i)=((!on r x k && !on r (step x i) k) && on q x i).toNat:=by
  unfold nn
  rw [get]
  cases h:x.testBit i.val <;>simp [slot,h,twice,Bool.and_comm]

theorem vertical (g r:Graph)(k i:Axis)(keep:agrees g r k)(sub:subgraph r g):
    eqs (on g) k i + count (nn r k (extras r g)) i =
      eqs (on r) k i + count (yes r k (extras r g)) i:=by
  let f:=fun (G:Graph) x=>equal (on G x k) (on G x i)
  have t(x:Nat)(h:x∈V):f g x+f g (step x i)+2*nn r k (extras r g) (slot x i)=
      f r x+f r (step x i)+2*yes r k (extras r g) (slot x i):=by
    unfold f yes
    rw [tt,Edge76.get,atSlot,extra,←keep x h,←keep _ (small _ _ h),same g,same r]
    have test:∀u v a b:Bool,(a=true→b=true)→
      equal u b+equal v b+2*((!u && !v)&&(b&& !a)).toNat =
      equal u a+equal v a+2*((u&&v)&&(b&& !a)).toNat:=by decide +kernel
    exact test _ _ _ _ (sub x h i)
  have w:=totalCong V _ _ t
  simp only [add,scale,repeatSum]at w
  change eqs (on g) k i+eqs (on g) k i+2*count (nn r k (extras r g)) i=
      eqs (on r) k i+eqs (on r) k i+2*count (yes r k (extras r g)) i at w
  omega

theorem vanishes (g r:Graph)(k:Axis)(keep:agrees g r k):
    count (nn r k (extras r g)) k=0 ∧ count (yes r k (extras r g)) k=0:=by
  have p(x:Nat)(hx:x∈V):value (extras r g) (slot x k)=false:=by
    rw [get,extra,keep x hx];simp
  have a(x:Nat)(hx:x∈V):nn r k (extras r g) (slot x k)=0:=by simp [nn,p x hx]
  have b(x:Nat)(hx:x∈V):yes r k (extras r g) (slot x k)=0:=by simp [yes,p x hx]
  unfold count
  rw [totalCong V _ _ a,totalCong V _ _ b,const]
  simp

theorem ledger (g r:Graph)(k:Axis)(keep:agrees g r k)(odd:oddShores r k):
    let U:=union g r
    8*(3*delta r g+Q (on U))+horFaces (on U) k dn + 8*N g r k =
      8*(Q (on r)+Y g r k)+horFaces (on U) k solid:=by
  let U:=union g r
  have keep0:agrees U r k:=by
    intro x hx
    change on r x k=(on g x k || on r x k)
    rw [keep x hx];simp
  have sub:subgraph r U:=by
    intro x _ i a;change (on g x i || on r x i)=true; simp [a]
  have match0:extras r U=extras r g:=by
    funext x;unfold extras U union;cases r x <;> cases g x <;> rfl
  have z:edgeCount (extras U r)=0:=by
    have e:=Edge76.eq (w (extras U r)) (fun _=>0) (by
      intro p h
      change ((r (addr p.2 p.1) && !(g (addr p.2 p.1) || r (addr p.2 p.1))).toNat)=0
      cases r (addr p.2 p.1) <;> cases g (addr p.2 p.1)<;>rfl)
    rw [mass]at e
    simpa [Edge76.sum,const]using e
  let R:=yes r k (extras r U)
  let S:=nn r k (extras r U)
  let h:=fun f=>hor k (fun a b=>census (on U) a b f)
  have p(a b:Axis):2*eqs (on U) a b+h dn a b+2*ver k (count S) a b=
      2*eqs (on r) a b+h solid a b+2*ver k (count R) a b:=by
    by_cases ab:a=b
    · subst b;rw [diag,diag];by_cases ak:a=k <;>simp [h,hor,ver,ak]
    by_cases ak:a=k
    · subst a
      have j:=vertical U r k b keep0 sub
      simp only [h,hor,ver,R,S,if_pos,if_neg (Ne.symm ab),true_or]
      omega
    by_cases bk:b=k
    · subst b;rw [sym (on U) a k,sym (on r) a k]
      have j:=vertical U r k a keep0 sub
      simp only [h,hor,ver,R,S,if_pos,if_neg ak,or_true,true_or]
      omega
    have j:=Mix91.horizontal U r k odd sub a b ak bk ab
    simp only [h,hor,ver,if_neg ak,if_neg bk,if_neg (show ¬ (a=k ∨ b=k ∨ a=b) by simp [ak,bk,ab])]
    omega
  have q:=congrArg box (funext fun a=>funext (p a))
  simp only [Balance75.plus,Balance75.times]at q
  change 2*gross (on U)+horFaces (on U) k dn+2*box (ver k (count S))=
      2*gross (on r)+horFaces (on U) k solid+2*box (ver k (count R)) at q
  rw [measured,measured,countG,countG]at q
  have cr:=verCount (count R) k
  have cs:=verCount (count S) k
  have zr:count S k=0 ∧ count R k=0:=vanishes U r k keep0
  have tr:total axes (count R)=2*sum R:=double R
  have ts:total axes (count S)=2*sum S:=double S
  have d:=difference U r
  change delta U r=0 at z
  have a:delta r U=delta r g:=by unfold delta;rw [match0]
  have b:sum R=Y g r k:=by unfold R Y;rw [match0]
  have c:sum S=N g r k:=by unfold S N;rw [match0]
  change 8*(3*delta r g+Q (on U))+horFaces (on U) k dn+8*N g r k=
    8*(Q (on r)+Y g r k)+horFaces (on U) k solid
  omega
#print axioms ledger
end Nil92
