import Pure91
namespace Mix91
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76 Matching91
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800
def union (g r:Graph)(e:Nat):=g e || r e
theorem horizontal (U r:Graph)(k:Axis)(odd:oddShores r k)
    (sub:subgraph r U)(a b:Axis)(ak:a≠k)(bk:b≠k)(ab:a≠b):
    2*eqs (on U) a b+census (on U) a b dn=2*eqs (on r) a b+census (on U) a b solid:=by
  have test:∀p q u v P Q T W:Bool,
      (p=true→P=true) → (q=true→Q=true) → (u=true→T=true) → (v=true→W=true) →
      even (p,q,u,v)=false →
      up (P,Q,T,W)+dn (p,q,u,v)=solid (P,Q,T,W)+up (p,q,u,v):=by decide +kernel
  have z(x:Nat)(h:x∈V):up (shape (on U) a b x)+dn (shape (on r) a b x)=
       solid (shape (on U) a b x)+up (shape (on r) a b x):=by
    exact test _ _ _ _ _ _ _ _ (sub x h a) (sub _ (small x b h) a)
       (sub x h b) (sub _ (small x a h) b) (odd x (List.mem_range.mp h) a b ab ak bk)
  have e:=totalCong V _ _ z
  rw [add,add]at e
  change census (on U) a b up+census (on r) a b dn=census (on U) a b solid+census (on r) a b up at e
  have p:=score (on U) (same U) a b
  have q:=score (on r) (same r) a b
  omega
def Y (g r:Graph)(k:Axis):=sum (yes r k (extras r g))
theorem ledger (g r:Graph)(k:Axis)(keep:agrees g r k)(odd:oddShores r k):
    let U:=union g r
    8*(3*delta r g+Q (on U))+horFaces (on U) k dn ≤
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
  let h:=fun f=>hor k (fun a b=>census (on U) a b f)
  have p(a b:Axis):2*eqs (on U) a b+h dn a b≤
      2*eqs (on r) a b+h solid a b+2*ver k (count R) a b:=by
    by_cases ab:a=b
    · subst b;rw [diag,diag];simp [h,hor]
    by_cases ak:a=k
    · subst a
      have j:=Sparse91.vertical U r k b keep0 sub
      simp only [h,hor,ver,R,if_pos,if_neg (Ne.symm ab),true_or]
      omega
    by_cases bk:b=k
    · subst b;rw [sym (on U) a k,sym (on r) a k]
      have j:=Sparse91.vertical U r k a keep0 sub
      simp only [h,hor,ver,R,if_pos,if_neg ak,or_true,true_or]
      omega
    have j:=horizontal U r k odd sub a b ak bk ab
    simp only [h,hor,if_neg (show ¬ (a=k ∨ b=k ∨ a=b) by simp [ak,bk,ab])]
    omega
  have q:=monoBox _ _ p
  simp only [Balance75.plus,Balance75.times]at q
  change 2*gross (on U)+horFaces (on U) k dn ≤2*gross (on r)+horFaces (on U) k solid+2*box (ver k (count R)) at q
  rw [measured,measured,countG,countG]at q
  have c:=verCount (count R) k
  have t:total axes (count R)=2*sum R:=double R
  have d:=difference U r
  change delta U r=0 at z
  have a:delta r U=delta r g:=by unfold delta;rw [match0]
  have b:sum R=Y g r k:=by unfold R Y;rw [match0]
  change 8*(3*delta r g+Q (on U))+horFaces (on U) k dn≤8*(Q (on r)+Y g r k)+horFaces (on U) k solid
  omega
#print axioms ledger
end Mix91
