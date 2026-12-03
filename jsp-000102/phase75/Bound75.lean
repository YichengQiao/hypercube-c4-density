import Balance75
namespace Bound75
open Core75 Fold75 Degree75 Balance75
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200

def blank (q : Shape):= (!q.1 && !q.2.1 && !q.2.2.1 && !q.2.2.2).toNat
def adjacent (q : Shape):= (q.1!=q.2.1 && q.2.2.1!=q.2.2.2).toNat
def changeSign (v a b : Bool):=if a=b then !v else v
def square (r t : Shape) : Shape :=
  (changeSign r.1 t.1 t.2.1,changeSign r.2.1 t.2.2.1 t.2.2.2,
   changeSign r.2.2.1 t.1 t.2.2.1,changeSign r.2.2.2 t.2.1 t.2.2.2)

theorem parity (E : Lab) (k a b : Axis) (ak:a≠k) (bk:b≠k) (x:Nat):
    even (shape (fold E k) a b x)=even (shape E a b x):=by
  have u : ∀ i j l m n p q r : Bool,
      even (square (i,j,l,m) (n,p,q,r))=even (i,j,l,m):=by decide +kernel
  have z:shape (fold E k) a b x=square (shape E a b x)
      (E x k,E (step x a) k,E (step x b) k,E (step (step x a) b) k):=by
    simp only [shape,square,changeSign,fold,if_neg ak,if_neg bk,commute x b a]
  rw [z]
  exact u _ _ _ _ _ _ _ _

theorem noSolid (g : Graph) (ok : free g) (a b : Axis) (ne:a≠b) (x:Nat) (v:x∈V) :
    solid (shape (on g) a b x)=0:=by
  have q:=ok x (List.mem_range.mp v) a b ne
  unfold solid shape
  cases a₀:on g x a <;> cases a₁:on g (step x b) a <;>
   cases b₀:on g x b <;> cases b₁:on g (step x a) b <;>simp_all

theorem noVer (g : Graph) (ok : free g) (k : Axis) :
    verFaces (on g) k solid=0:=by
  have z (b : Axis) (m:k≠b): census (on g) k b solid=0:=by
    unfold census
    rw [totalCong _ _ (fun _=>0) (noSolid g ok k b m),const]
    simp
  have v:ver k (fun b=>census (on g) k b solid)=(fun _ _=>0):=by
    funext a b
    by_cases x:a=k <;>by_cases y:b=k <;> simp [ver,x,y,z,Ne.symm]
  simp [verFaces,v,box,const]

theorem monoBox (f l : Tile) (u:∀ a b, f a b≤l a b) : box f≤box l :=by
  apply totalLe;intro a _
  apply totalLe;intro b _
  exact u a b

theorem upper (g : Graph) (ok : free g) (k : Axis) :
    let E:=on g
    7*horFaces E k up+horFaces (fold E k) k up ≤
      8*horFaces E k blank+horFaces E k adjacent+horFaces E k dn:=by
  let E:=on g
  have val : ∀ a b c d : Bool, let r:=(a,b,c,d)
    solid r=0 → 7*up r+(even r).toNat=8*blank r+adjacent r+dn r:=by decide +kernel
  have u : ∀ a b c d : Bool, up (a,b,c,d)≤(even (a,b,c,d)).toNat:=by decide +kernel
  have w (a b:Axis):
      7*hf E k up a b+hf (fold E k) k up a b ≤
        8*hf E k blank a b+hf E k adjacent a b+hf E k dn a b:=by
    by_cases skip:a=k∨b=k∨a=b
    · simp [hf,hor,skip]
    have ak:a≠k:=fun x=>skip (.inl x)
    have bk:b≠k:=fun x=>skip (.inr (.inl x))
    have ne:a≠b:=fun x=>skip (.inr (.inr x))
    simp only [hf,hor,if_neg skip,census,←scale,←add]
    apply totalLe;intro x hx
    let r:=shape E a b x
    let t:=shape (fold E k) a b x
    have h:7*up r+(even r).toNat=8*blank r+adjacent r+dn r:=
       val _ _ _ _ (noSolid g ok a b ne x hx)
    have bnd:up t≤(even t).toNat:=u _ _ _ _
    have eq:even t=even r:=parity E k a b ak bk x
    rw [eq] at bnd
    change 7*up r+up t ≤ 8*blank r+adjacent r+dn r
    omega
  have v:=monoBox _ _ w
  simp only [plus,times] at v
  exact v

theorem bound (g : Graph) (ok : free g) (k : Axis) :
    let E:=on g
    192*edgeCount g+56*Q E+8*Q (fold E k)+6*horFaces E k dn+
        horFaces (fold E k) k dn+12*verFaces E k twin ≤
      131072+8*horFaces E k blank+horFaces E k adjacent:=by
  have a:=identity g k
  have b:=upper g ok k
  have c:=noVer g ok k
  dsimp only at *
  omega

def oddShores (g : Graph) (k : Axis) :=
  ∀ x<256,∀ a b : Axis,a≠b → a≠k → b≠k → even (shape (on g) a b x)=false

theorem clean (g:Graph) (k:Axis) (odd:oddShores g k) (f:Shape→Nat)
    (cancel:∀ q,even q=false → f q=0) : horFaces (on g) k f=0:=by
  have v:hor k (fun a b=>census (on g) a b f)=(fun _ _=>0):=by
    funext a b
    by_cases skip:a=k∨b=k∨a=b
    · simp [hor,skip]
    have ak:a≠k:=fun x=>skip (.inl x)
    have bk:b≠k:=fun x=>skip (.inr (.inl x))
    have ne:a≠b:=fun x=>skip (.inr (.inr x))
    simp only [hor,if_neg skip,census]
    have p:=totalCong V _ (fun _=>0) (fun x hx=>cancel _ (odd x (List.mem_range.mp hx) a b ne ak bk))
    simpa only [const,Nat.mul_zero] using p
  simp [horFaces,v,box,const]

theorem twoOdd (g : Graph) (ok : free g) (k : Axis) (odd : oddShores g k) :
    edgeCount g≤682:=by
  have t: ∀ a b c d : Bool, even (a,b,c,d)=false →
      blank (a,b,c,d)=0 ∧ adjacent (a,b,c,d)=0:=by decide +kernel
  have z:=clean g k odd blank (fun q h=>(t _ _ _ _ h).1)
  have y:=clean g k odd adjacent (fun q h=>(t _ _ _ _ h).2)
  have h:=bound g ok k
  dsimp only at h
  omega

#print axioms bound
#print axioms twoOdd
end Bound75
