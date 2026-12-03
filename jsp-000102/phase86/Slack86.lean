import Subset85
namespace Slack86
open Core75 Fold75 Degree75 Shared78 Defect80 Exchange85 Subset85
set_option maxHeartbeats 1500000
set_option maxRecDepth 5600

def union (g W:Graph)(x:Nat):=g x || W x
def A:=joint
def M (g W:Graph)(x:Nat):=(!g x) && W x
def price (J:Graph)(f:Shape→Nat)(a b:Axis)(x:Nat):=
  if a=b then 0 else f (shape (on J) a b x)
def canc (W:Graph)(a b:Axis)(x:Nat):=(four (one W) a b x)/2

theorem portions (g W:Graph):edgeCount (union g W)=edgeCount g+edgeCount (M g W) ∧
    edgeCount (A g W)+edgeCount (M g W)=edgeCount W:=by
  have q:marked (union g W)=(fun a x=>marked g a x+marked (M g W) a x):=by
    funext a x;unfold marked on union M
    cases g (addr x a)<;>cases W (addr x a)<;>rfl
  have t:marked W=(fun a x=>marked (A g W) a x+marked (M g W) a x):=by
    funext a x;unfold marked on A joint M
    cases g (addr x a)<;>cases W (addr x a)<;>rfl
  have r:=congrArg Charge79.sum q
  have s:=congrArg Charge79.sum t
  rw [Charge79.plus,weight,weight,weight]at r s
  omega

theorem censusJ (J:Graph):
    24*edgeCount J+8*Q (on J)+totalP (price J dn)=16384+totalP (price J up):=by
  let base:=fun(a b:Axis)=>if a=b then 512 else 256
  have h(a b:Axis):2*eqs (on J) a b+total V (price J dn a b)=
       base a b+total V (price J up a b):=by
    by_cases n:a=b
    · subst b
      have p:∀u:Bool,equal u u=1:=by decide +kernel
      unfold price; simp [eqs,base,p,const,vLen]
    unfold base price;rw [if_neg n];simp only [if_neg n]
    exact score _ (same J) a b
  have b:box base=18432:=by decide +kernel
  have e:=totalCong axes _ _ (fun a _=>totalCong axes _ _ (fun b _=>h a b))
  simp only [add,scale] at e
  change 2*gross (on J)+totalP (price J dn)=box base+totalP (price J up)at e
  rw [b,measured,countG]at e
  omega
theorem site (g W:Graph)(o:free g)(h:Ledger80.represents g W)
    (a b:Axis)(x:Nat)(hx:x∈V):
    2*(price (union g W) up a b x+canc (A g W) a b x)+odd W a b x≤four (one W) a b x:=by
  have t:∀u v w z i j k l:Bool,¬(u=true ∧ w=true ∧ z=true ∧ v=true)→
      even (u,v,w,z)=!(even (i,j,k,l))→
      2*(up (u||i,v||j,w||k,z||l) +
       ((u&&i).toNat+(v&&j).toNat+(w&&k).toNat+(z&&l).toNat)/2)+
      (1-(even (i,j,k,l)).toNat)≤i.toNat+j.toNat+k.toNat+l.toNat:=by decide +kernel
  unfold price canc odd four one defect
  by_cases n:a=b
  · simp [n]
  simp only [if_neg n,if_neg (Ne.symm n)]
  exact t _ _ _ _ _ _ _ _ (o x (List.mem_range.mp hx) a b n) (h x hx a b n)

theorem budget (g W:Graph)(o:free g)(h:Ledger80.represents g W)(e:edgeCount g=683):
    scaled g+16*(1+3*edgeCount (M g W)+Q (on (union g W)))+
       2*(totalP (price (union g W) dn)+totalP (canc (A g W)))≤56*edgeCount W:=by
  have k:=totalLe axes _ _ (fun a _=>totalLe axes _ _ (fun b _=>totalLe V _ _ (site _ _ o h a b)))
  simp only [add,scale] at k
  change 2*(totalP (price (union g W) up)+totalP (canc (A g W)))+
    totalP (odd W)≤totalP (four (one W))at k
  rw [Subset85.parity _ _ h,times,mass]at k
  have y:=censusJ (union g W)
  rw [(portions g W).1,e]at y
  omega

theorem tiers (g W:Graph)(o:free g)(h:Ledger80.represents g W)
    (e:edgeCount g=683)(t:edgeCount W=15)(r:5≤edgeCount (M g W)):
    scaled g≤8*73 ∧ (6≤edgeCount (M g W)→scaled g≤8*67) ∧
     (7≤edgeCount (M g W)→scaled g≤8*61):=by
  have q:=budget g W o h e
  omega
theorem additions (g W:Graph)(o:free g)(h:Ledger80.represents g W)
    (e:edgeCount g=683)(t:edgeCount W=15)(p:456≤scaled g):
    24*edgeCount (M g W)+8*Q (on (union g W))+totalP (price (union g W) dn)+
      totalP (canc (A g W))≤8*23 :=by
  have q:=budget g W o h e
  omega
theorem deletions (g W:Graph)(o:free g)(h:Ledger80.represents g W)
    (e:edgeCount g=683)(t:edgeCount W=15)(p:456≤scaled g)(r:5≤edgeCount (M g W)):
    ∃k:Nat,(k=5 ∨ k=6 ∨ k=7) ∧ edgeCount (M g W)=k ∧
      totalP (canc (A g W))≤8*(23-3*k) :=by
  have q:=additions g W o h e t p
  exact ⟨edgeCount (M g W),by omega,rfl,by omega⟩
theorem ledger (g W:Graph)(h:Ledger80.represents g W):
    2*totalP (canc W)+scaled g=56*edgeCount W:=by
  have t:∀u v w z:Bool,let x:=u.toNat+v.toNat+w.toNat+z.toNat
     2*(x/2)+(1-(even (u,v,w,z)).toNat)=x:=by decide +kernel
  have l(a b:Axis)(x:Nat):2*canc W a b x+odd W a b x=four (one W) a b x:=by
    unfold canc odd four one defect
    by_cases n:a=b
    · simp [n]
    simp only [if_neg n,if_neg (Ne.symm n)];exact t _ _ _ _
  have k:=totalCong axes _ _ (fun a _=>totalCong axes _ _ (fun b _=>totalCong V _ _ (fun x _=>l a b x)))
  simp only [add,scale]at k
  change 2*totalP (canc W)+totalP (odd W)=totalP (four (one W))at k
  rw [Subset85.parity _ _ h,times,mass]at k
  omega
theorem exact (g W:Graph)(h:Ledger80.represents g W)(d:scaled g=456)(t:edgeCount W=15):
    totalP (canc W)=8*24:=by
  have q:=ledger _ _ h
  omega
#print axioms ledger
#print axioms exact
#print axioms additions
#print axioms deletions
#print axioms budget
#print axioms tiers
end Slack86
