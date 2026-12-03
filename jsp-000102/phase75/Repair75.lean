import Witness75
namespace Repair75
open Core75 Fold75 Degree75 Balance75 Bound75
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600

def extras (g r:Graph):Graph:=fun i=>r i && !g i
def delta (g r:Graph):=edgeCount (extras g r)
def agrees (g r:Graph) (k:Axis):=∀ x∈V,on r x k=on g x k

theorem difference (g r:Graph):
    edgeCount r+delta r g=edgeCount g+delta g r:=by
  unfold delta edgeCount
  rw [←add,←add]
  apply totalCong;intro a _
  rw [←add,←add]
  apply totalCong;intro x _
  unfold on extras
  cases g (addr x a) <;>cases r (addr x a) <;> rfl

theorem chargeFull (g r:Graph) (sq:free g) (k:Axis) (keep:agrees g r k):
    verFaces (on r) k solid≤8*delta g r:=by
  let e:=on (extras g r)
  have point (a:Axis) (ne:k≠a) (x:Nat) (hx:x∈V):
      solid (shape (on r) k a x)≤(e x a).toNat+(e (step x k) a).toNat:=by
    have clean:=noSolid g sq k a ne x hx
    have go:∀ p q u v z w : Bool, solid (p,q,u,v)=0 →
        solid (p,q,z,w)≤(z && !u).toNat+(w && !v).toNat:=by decide +kernel
    unfold shape
    rw [keep x hx,keep _ (small x a hx)]
    exact go _ _ _ _ _ _ clean
  have bound (a:Axis) (ne:k≠a):census (on r) k a solid≤2*dir e a:=by
    have u:=totalLe V _ _ (point a ne)
    rw [add,repeatSum (fun x=>(e x a).toNat) k] at u
    change census (on r) k a solid≤dir e a+dir e a at u
    omega
  have v (a b : Axis):vf (on r) k solid a b ≤ 2*ver k (dir e) a b:=by
    by_cases x:a=k <;>by_cases y:b=k <;>simp [vf,ver,x,y,bound,Ne.symm]
  have z:=monoBox _ _ v
  rw [times] at z
  change verFaces (on r) k solid≤2*box (ver k (dir e)) at z
  have n:=verCount (dir e) k
  change _+_=2*totD e at n
  have d:totD e=2*delta g r:=countG _
  omega

theorem oddFold (r : Graph) (k : Axis) (ok : oddShores r k) :
    horFaces (on r) k up=0 ∧ horFaces (fold (on r) k) k up=0:=by
  have t:∀ a b c d : Bool, even (a,b,c,d)=false → up (a,b,c,d)=0:=by decide +kernel
  refine ⟨clean r k ok up (fun q h=>t _ _ _ _ h),?_⟩
  have v:hor k (fun a b=>census (fold (on r) k) a b up)=(fun _ _=>0):=by
    funext a b
    by_cases skip:a=k∨b=k∨a=b
    · simp [hor,skip]
    have ak:a≠k:=fun x=>skip (.inl x)
    have bk:b≠k:=fun x=>skip (.inr (.inl x))
    have ne:a≠b:=fun x=>skip (.inr (.inr x))
    simp only [hor,if_neg skip,census]
    have point (x : Nat) (h:x∈V) : up (shape (fold (on r) k) a b x)=0:=by
      apply t
      exact (parity _ k a b ak bk x).trans (ok x (List.mem_range.mp h) a b ne ak bk)
    rw [totalCong _ _ (fun _=>0) point,const];simp
  simp [horFaces,v,box,const]

theorem cost (g r:Graph) (sq:free g) (k:Axis) (keep:agrees g r k) (odd:oddShores r k):
    192*edgeCount g+96*delta g r+56*Q (on r)+8*Q (fold (on r) k)+
      12*verFaces (on r) k twin ≤131072+192*delta r g:=by
  have e:=identity r k
  have z:=chargeFull g r sq k keep
  have h:=oddFold r k odd
  have l:=difference g r
  dsimp only at e
  omega

def extendable (g : Graph) (k : Axis):= ∃ r,agrees g r k ∧ oddShores r k ∧ delta r g=0

theorem sparseRepair (g r:Graph) (sq:free g) (big:683≤edgeCount g)
    (k:Axis) (keep:agrees g r k) (odd:oddShores r k) :
    delta g r < 2*delta r g:=by
  have h:=cost g r sq k keep odd
  omega

theorem sharp (k : Axis) :
    (∀ g,free g → extendable g k → edgeCount g≤682) ∧
      ∃ g,free g ∧ extendable g k ∧ edgeCount g=682:=by
  constructor
  · rintro g sq ⟨r,p,q,z⟩
    have h:=cost g r sq k p q
    omega
  · obtain ⟨g,ok,odd,wt⟩:=(Witness75.sharp k).2
    refine ⟨g,ok,⟨g,fun _ _=>rfl,odd,?_⟩,wt⟩
    simp [delta,edgeCount,on,extras,const]
#print axioms cost
#print axioms sparseRepair
#print axioms sharp
end Repair75
