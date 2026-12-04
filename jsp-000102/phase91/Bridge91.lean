import Pay91
import PairBase78
namespace Bridge91
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76
set_option maxHeartbeats 1800000
theorem noDn (r : Graph) (k : Axis) (ok : oddShores r k) :
    horFaces (on r) k dn=0 ∧ horFaces (fold (on r) k) k dn=0:=by
  have t:∀ a b c d : Bool, even (a,b,c,d)=false → dn (a,b,c,d)=0:=by decide +kernel
  refine ⟨clean r k ok dn (fun q h=>t _ _ _ _ h),?_⟩
  have v:hor k (fun a b=>census (fold (on r) k) a b dn)=(fun _ _=>0):=by
    funext a b
    by_cases skip:a=k∨b=k∨a=b
    · simp [hor,skip]
    have ak:a≠k:=fun x=>skip (.inl x)
    have bk:b≠k:=fun x=>skip (.inr (.inl x))
    have ne:a≠b:=fun x=>skip (.inr (.inr x))
    simp only [hor,if_neg skip,census]
    have point (x : Nat) (h:x∈V) : dn (shape (fold (on r) k) a b x)=0:=by
      apply t
      exact (parity _ k a b ak bk x).trans (ok x (List.mem_range.mp h) a b ne ak bk)
    rw [totalCong _ _ (fun _=>0) point,const];simp
  simp [horFaces,v,box,const]
def mask(b:Bool):=if b then solid else twin
theorem vertical (g:Graph)(k:Axis)(b:Bool):
    ∃n,verFaces (on g) k (mask b)=8*n:=by
  let m:=fun j=>census (on g) k j (mask b)
  let y:=fun j=>if j=k then 0 else m j/4
  have point(j:Axis):m j=4*y j+(if j=k then m k else 0):=by
    by_cases p:j=k
    · subst j;simp [y]
    let f:=fun x=>mask b (shape (on g) k j x)
    have u(x:Nat):f (step x k)=f x:=by
      unfold f shape;rw [twice,commute x k j,same,same]
      have a:∀b r s t u:Bool,mask b (r,s,u,t)=mask b (r,s,t,u):=by decide +kernel
      exact a _ _ _ _ _
    have v(x:Nat):f (step x j)=f x:=by
      unfold f shape;rw [twice,commute x j k,same,same]
      have a:∀b r s t u:Bool,mask b (s,r,t,u)=mask b (r,s,t,u):=by decide +kernel
      exact a _ _ _ _ _
    obtain ⟨t,h⟩:=PairBase78.four f k j (Ne.symm p) u v
    change m j=4*t at h
    simp only [y,if_neg p]
    omega
  have j:=totalCong axes _ _ (fun i _=>point i)
  rw [add,scale,pick axes Sites75.nodup,if_pos (Sites75.member _)]at j
  have s:=verCount m k
  refine ⟨total axes y,?_⟩
  change box (ver k m)=_
  omega
def boards(x y p F:Nat):Prop:=
  (x=7 ∧ y=0 ∧ p=1 ∧ (F=2 ∨ F=3)) ∨
  (F=3 ∧ ((x=5 ∧ y=1 ∧ p=1) ∨ (x=6 ∧ y=0 ∧ p=2) ∨ (x=4 ∧ y=2 ∧ p=0)))
def row(g r:Graph)(k:Axis):Prop:=boards (Q (on r)) (Mix91.Y g r k)
  ((Q (on r)+Q (fold (on r) k))/6) (horFaces (on (Mix91.union g r)) k solid/8)
theorem classify (g r:Graph)(f:free g)(n:683≤edgeCount g)(k:Axis)
    (b:agrees g r k)(o:oddShores r k)(l:delta g r+delta r g≤4):
    edgeCount g=683 ∧ row g r k:=by
  obtain ⟨m,a⟩:=Pure91.roles g r f n k b o l
  have t:=Pay91.bounds g r f n k b o l
  have c:=Budget76.cost g r f k b o
  have j:=Sectors76.entire r k o
  have v:=Mix91.ledger g r k b o
  obtain ⟨z,u⟩:=vertical r k true
  obtain ⟨w,h⟩:=vertical r k false
  change verFaces (on r) k solid=8*z at u
  change verFaces (on r) k twin=8*w at h
  have e:=Balance75.identity r k
  have i:=oddFold r k o
  have di:=noDn r k o
  unfold waste at c
  dsimp only [Mix91.Y] at j v t e
  have s:(Q (on r)+(Q (on r)+Q (fold (on r) k))/6)%2=0:=by omega
  clear e u h i
  unfold row boards Mix91.Y
  omega
theorem upper (g r:Graph)(ok:free g)(k:Axis)(keep:agrees g r k)(o:oddShores r k)
    (l:delta g r+delta r g≤4)
    (excluded:edgeCount g=683→delta r g=3→delta g r=1→row g r k→False):
    edgeCount g≤682:=by
  by_cases big:683≤edgeCount g
  · obtain ⟨m,a⟩:=Pure91.roles _ _ ok big k keep o l
    obtain ⟨n,b⟩:=classify _ _ ok big k keep o l
    exact False.elim (excluded n m a b)
  omega
#print axioms classify
#print axioms upper
end Bridge91
