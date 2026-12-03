import Bound75
namespace Exact75
open Core75 Fold75 Degree75 Balance75 Bound75
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def loss (g : Graph) (k : Axis) :=
  let F:=fold (on g) k
  8*Q F+2*horFaces F k dn+horFaces F k adjacent

theorem exactCut (g : Graph) (ok : free g) (k : Axis) :
    let E:=on g
    192*edgeCount g+56*Q E+loss g k+6*horFaces E k dn+12*verFaces E k twin=
      131072+8*horFaces E k blank+horFaces E k adjacent:=by
  let E:=on g
  have split:∀ a b c d:Bool,let q:=(a,b,c,d)
    up q+adjacent q+dn q=(even q).toNat ∧ up q=blank q+solid q:=by decide +kernel
  have h(a b:Axis):
      7*hf E k up a b+hf (fold E k) k up a b+hf (fold E k) k adjacent a b+hf (fold E k) k dn a b =
        8*hf E k blank a b+hf E k adjacent a b+hf E k dn a b:=by
    by_cases skip:a=k∨b=k∨a=b
    · simp [hf,hor,skip]
    have ak:a≠k:=fun x=>skip (.inl x)
    have bk:b≠k:=fun x=>skip (.inr (.inl x))
    have ne:a≠b:=fun x=>skip (.inr (.inr x))
    simp only [hf,hor,if_neg skip,census,←scale,←add]
    apply totalCong;intro x hx
    let r:=shape E a b x
    let t:=shape (fold E k) a b x
    have l:up r+adjacent r+dn r=(even r).toNat ∧ up r=blank r+solid r:=split _ _ _ _
    have u:up t+adjacent t+dn t=(even t).toNat:=(split _ _ _ _).1
    have z:solid r=0:=noSolid g ok a b ne x hx
    have m:even t=even r:=parity E k a b ak bk x
    rw [m] at u
    change 7*up r+up t+adjacent t+dn t=8*blank r+adjacent r+dn r
    omega
  have e:=congrArg box (funext fun a=>funext (h a))
  simp only [plus,times] at e
  change 7*horFaces E k up+horFaces (fold E k) k up+horFaces (fold E k) k adjacent+
    horFaces (fold E k) k dn=8*horFaces E k blank+horFaces E k adjacent+horFaces E k dn at e
  unfold E at e
  have m:=identity g k
  have z:=noVer g ok k
  dsimp only [loss] at *
  omega

def different (a b:Axis) (f:Tile):=if a=b then 0 else f a b
def all (E:Lab) (f:Shape→Nat):=box fun a b=>different a b (fun s t=>census E s t f)
theorem totalBox (u:Axis→Tile):
    total axes (fun k=>box (u k))=box (fun a b=>total axes fun k=>u k a b):=by
  unfold box
  rw [swapTotals]
  apply totalCong;intro a _
  exact swapTotals _ _ _
theorem horAll (E:Lab) (f:Shape→Nat):
    total axes (fun k=>horFaces E k f)=6*all E f:=by
  unfold horFaces all
  rw [totalBox,←times]
  apply congrArg box
  funext a b
  by_cases ab:a=b
  · simp [hor,different,ab,const]
  have t : ∀ a b:Axis,a≠b → total axes (fun k=>if a=k∨b=k then 0 else 1)=6:=by decide +kernel
  let n:=census E a b f
  have u(k:Axis):hor k (fun s t=>census E s t f) a b=n*(if a=k∨b=k then 0 else 1):=by
    by_cases e:a=k∨b=k <;>simp [hor,ab,e,n]
  simp only [u,scale,t a b ab,different,if_neg ab,n,Nat.mul_comm]

theorem twinAll (E:Lab):
    total axes (fun k=>verFaces E k twin)=all E dn:=by
  unfold verFaces all
  rw [totalBox];apply congrArg box
  funext a b
  by_cases ab:a=b
  · subst b
    have t:∀k,ver k (fun b=>census E k b twin) a a=0:=by
      intro k;by_cases e:a=k <;>simp [ver,e]
    simp [different,t,const]
  have n:axes.Nodup:=by decide +kernel
  have m:∀ k:Axis,k∈axes:=by decide +kernel
  have u(k:Axis):ver k (fun z=>census E k z twin) a b=
     (if k=a then census E a b twin else 0)+(if k=b then census E b a twin else 0):=by
    by_cases e:k=a
    · subst k;simp [ver,ab,Ne.symm ab]
    by_cases d:k=b
    · subst k;simp [ver,ab,Ne.symm ab]
    simp [ver,e,d,Ne.symm e,Ne.symm d]
  simp only [u,add,different,if_neg ab]
  rw [pick axes n a,pick axes n b,if_pos (m a),if_pos (m b)]
  unfold census;rw [←add];apply totalCong;intro x _
  have v:∀ p q r s:Bool,twin (p,q,r,s)+twin (r,s,p,q)=dn (p,q,r,s):=by decide +kernel
  exact v _ _ _ _

def constant (a b:Axis):=if a=b then 512 else 256
theorem wedge (g:Graph) (ok:free g):
    24*edgeCount g+8*Q (on g)+all (on g) dn=16384+all (on g) blank:=by
  let E:=on g
  let f:=fun t a b=>census E a b t
  have p(a b:Axis): 2*eqs E a b+different a b (f dn)=constant a b+different a b (f blank):=by
    by_cases ab:a=b
    · subst b;simp [different,constant,diag]
    have j:census E a b up=census E a b blank:=by
      apply totalCong;intro x hx
      have t:∀ p q r s:Bool,solid (p,q,r,s)=0 → up (p,q,r,s)=blank (p,q,r,s):=by decide +kernel
      exact t _ _ _ _ (noSolid g ok a b ab x hx)
    have e:=score E (same g) a b
    simp [different,ab,constant,f,j] at *
    exact e
  have z:=congrArg box (funext fun a=>funext (p a))
  simp only [plus,times] at z
  have num: box constant=18432:=by decide +kernel
  change 2*gross (on g)+all (on g) dn=box constant+all (on g) blank at z
  rw [measured,countG,num] at z
  omega

theorem allAxes (g : Graph) (ok : free g):
    384*edgeCount g+64*Q (on g)+total axes (loss g)=262144+6*all (on g) adjacent:=by
  have e:=totalCong axes _ _ (fun k _=>exactCut g ok k)
  simp only [add,scale,const,axLen,horAll,twinAll] at e
  have w:=wedge g ok
  omega
#print axioms exactCut
#print axioms allAxes
end Exact75
