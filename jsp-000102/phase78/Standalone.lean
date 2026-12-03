import Std
-- Two and three coordinate cuts of the eight-cube.

-- phase75/Core75.lean
section

namespace Core75

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
abbrev Axis := Fin 8
abbrev Graph := Nat → Bool
def axes := List.finRange 8
def step (x : Nat) (a : Axis) := x ^^^ 2^a.val
def addr (x : Nat) (a : Axis) := 8*min x (step x a)+a.val
def on (g : Graph) (x : Nat) (a : Axis) := g (addr x a)
def free (g : Graph) : Prop := ∀ x<256, ∀ i j : Axis, i≠j →
  ¬(on g x i=true ∧ on g x j=true ∧ on g (step x i) j=true ∧ on g (step x j) i=true)
def total (xs : List α) (f : α→Nat) := (xs.map f).sum
def deg (g : Graph) (x : Nat) := total axes fun i=>(on g x i).toNat
theorem totalCong (l : List α) (f g : α→Nat) (eq : ∀ x∈l,f x=g x) :
    total l f=total l g := congrArg List.sum (List.map_congr_left eq)
theorem totalLe (l : List α) (f g : α→Nat) (le : ∀ x∈l,f x≤g x) :
    total l f≤total l g := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons x xs ih=>
    have a:=le x (by simp); have b:=ih (fun r hr=>le r (by simp [hr]))
    change f x+total xs f≤g x+total xs g
    omega
theorem add (l : List α) (f g : α→Nat) :
    total l (fun x=>f x+g x)=total l f+total l g := by
  induction l with
  | nil=>rfl
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons] at ih ⊢;omega
theorem scale (l : List α) (a : Nat) (f : α→Nat) :
    total l (fun x=>a*f x)=a*total l f := by
  induction l with
  | nil=>simp [total]
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢;omega
theorem const (l : List α) (a : Nat) : total l (fun _=>a)=l.length*a := by
  induction l with
  | nil=>simp [total]
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢;omega
theorem swapTotals (l : List α) (m : List β) (f : α→β→Nat) :
    total l (fun x=>total m (f x))=total m (fun y=>total l (fun x=>f x y)) := by
  induction l with
  | nil=>change 0=total m (fun _=>0);simp [const]
  | cons a t ih=>
    change total m (f a)+total t _=total m (fun y=> f a y+total t (fun x=>f x y))
    rw [add,ih]

def V:=List.range 256
def edgeCount (g : Graph) := total axes fun i=>
  total (V.filter (fun x=> !x.testBit i.val)) (fun x=>(on g x i).toNat)

theorem twice (x : Nat) (i : Axis) : step (step x i) i=x := by
  simp [step,Nat.xor_assoc]
theorem commute (x : Nat) (a b : Axis) : step (step x a) b=step (step x b) a := by
  simp only [step,Nat.xor_assoc]; rw [Nat.xor_comm (2^a.val)]
theorem small (x : Nat) (k : Axis) (hx : x∈V) : step x k∈V := by
  have t : ∀ k : Axis, 2^k.val < 2^8 :=by decide +kernel
  have u : x<2^8:=by simpa [V] using hx
  exact List.mem_range.mpr (Nat.xor_lt_two_pow u (t k))
theorem same (g : Graph) (x : Nat) (k : Axis) : on g (step x k) k=on g x k:=by
  simp [on,addr,twice,Nat.min_comm]
theorem pick (l : List α) [DecidableEq α] (nd : l.Nodup) (x : α) (f : α→Nat) :
    total l (fun y=>if y=x then f y else 0) = if x∈l then f x else 0 :=by
  induction l with
  | nil=>simp [total]
  | cons a l ih=>
    have z:=List.nodup_cons.mp nd
    change (if a=x then f a else 0)+total l _=_
    rw [ih z.2]
    by_cases e:a=x
    · subst a;simp [z.1]
    · simp [e,Ne.symm e]

theorem repeatSum (f : Nat→Nat) (a : Axis) :
    total V (fun x=>f (step x a))=total V f:=by
  have hit (x y : Nat) : (y=step x a)=(x=step y a):=by
    apply propext
    constructor <;> intro e <;> rw [e,twice]
  let F:=fun x y=>if y=step x a then f y else 0
  have p : total V (fun x=>total V (F x))=total V (fun x=>f (step x a)):=by
    apply totalCong;intro x hx
    unfold F
    rw [pick V List.nodup_range,if_pos (small x a hx)]
  rw [←p,swapTotals]
  apply totalCong;intro y hy
  have eq : (fun x=>F x y)=(fun x=>if x=step y a then f y else 0):=by
    funext x; unfold F; simp only [hit x y]
  rw [eq,pick V List.nodup_range,if_pos (small y a hy)]

theorem filtered (xs : List α) (p : α→Bool) (f : α→Nat) :
    total (xs.filter p) f=total xs (fun x=>if p x then f x else 0) :=by
  induction xs with
  | nil=>rfl
  | cons a l ih=>cases h:p a <;> simp [total,h] at * <;> omega

theorem handshake (g : Graph) : total V (deg g)=2*edgeCount g:=by
  unfold edgeCount deg
  rw [swapTotals,←scale]
  apply totalCong;intro k _
  rw [filtered]
  let f:=fun x=>if !x.testBit k.val then (on g x k).toNat else 0
  change _=2*total V f
  have a:=repeatSum f k
  have z : total V (fun x=>(on g x k).toNat)=total V f+total V (fun x=>f (step x k)):=by
    rw [←add];apply totalCong;intro x _
    have e:(step x k).testBit k.val= !(x.testBit k.val):=by
      simp [step,Nat.testBit_xor,Nat.testBit_two_pow]
    cases b:x.testBit k.val <;> simp [f,b,e,same]
  omega
end Core75
end

-- phase75/Fold75.lean
section
namespace Fold75
open Core75
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
abbrev Lab := Nat→Axis→Bool
def fold (E : Lab) (k : Axis) : Lab := fun x i =>
  if i=k then E x i else if E x k=E (step x i) k then !(E x i) else E x i
def steady (E : Lab) := ∀ x i,E (step x i) i=E x i

theorem stay (E : Lab) (ok : steady E) (k : Axis) : steady (fold E k):=by
  intro x i
  simp [fold,twice,ok x i,eq_comm]

abbrev Shape:=Bool×Bool×Bool×Bool
def shape (E : Lab) (a b : Axis) (x : Nat) : Shape :=
  (E x a,E (step x b) a,E x b,E (step x a) b)
def even (q : Shape) := !(q.1 ^^ q.2.1 ^^ q.2.2.1 ^^ q.2.2.2)
def up (q : Shape):= (q.1==q.2.1 && q.2.1==q.2.2.1 && q.2.2.1==q.2.2.2).toNat
def dn (q : Shape):= (q.1==q.2.1 && q.2.1!=q.2.2.1 && q.2.2.1==q.2.2.2).toNat
def solid (q : Shape):= (q.1 && q.2.1 && q.2.2.1 && q.2.2.2).toNat
def twin (q : Shape):= (q.1 && q.2.1 && !q.2.2.1 && !q.2.2.2).toNat
def corners (f : Bool→Bool→Nat) (q : Shape):=
  f q.1 q.2.2.1 + f q.1 q.2.2.2 + f q.2.1 q.2.2.1 + f q.2.1 q.2.2.2
def equal (a b : Bool):=(a==b).toNat
def second (_ b : Bool):=b.toNat
def eqs (E : Lab) (a b : Axis):=total V fun x=>equal (E x a) (E x b)
def dir (E : Lab) (a : Axis):=total V fun x=>(E x a).toNat
def census (E : Lab) (a b : Axis) (f : Shape→Nat):=total V fun x=>f (shape E a b x)

theorem around (E : Lab) (s : steady E) (a b : Axis) (f : Bool→Bool→Nat) :
    census E a b (corners f)=4*total V (fun x=>f (E x a) (E x b)):=by
  let F:=fun x=>f (E x a) (E x b)
  have p (x : Nat) : corners f (shape E a b x)=
      F x+F (step x a)+F (step x b)+F (step (step x a) b):=by
    have t:E (step (step x a) b) a=E (step x b) a:=by rw [commute,s]
    simp only [corners,shape,F,t,s (step x a) b,s x a,s x b]
  unfold census
  simp only [p,add]
  rw [repeatSum (fun y=>F (step y b)) a,repeatSum F a,repeatSum F b]
  change _=4*total V F
  omega

theorem score (E : Lab) (s : steady E) (a b : Axis) :
    2*eqs E a b+census E a b dn=256+census E a b up:=by
  have val : ∀ x y u v : Bool, let z:=(x,y,u,v)
    corners equal z+2*dn z=2+2*up z:=by decide +kernel
  have h:=totalCong V _ _ (fun x _=>val (E x a) (E (step x b) a) (E x b) (E (step x a) b))
  change total V (fun x=>corners equal (shape E a b x)+2*dn (shape E a b x))=
    total V (fun x=>2+2*up (shape E a b x)) at h
  simp only [add,scale,const] at h
  change census E a b (corners equal)+2*census E a b dn=512+2*census E a b up at h
  have z:=around E s a b equal
  change _=4*eqs E a b at z
  omega

def invert (q : Shape):Shape:=if q.1=q.2.1 then
    (q.1,q.2.1,!q.2.2.1,!q.2.2.2) else q

theorem inverted (E : Lab) (s : steady E) (a b : Axis) (ne : b≠a) (x : Nat):
    shape (fold E a) a b x=invert (shape E a b x):=by
  have t:E (step (step x a) b) a=E (step x b) a:=by rw [commute,s]
  by_cases c:E x a=E (step x b) a <;> simp [shape,invert,fold,ne,s x a,t,c]

theorem normal (E : Lab) (s : steady E) (a b : Axis) (ne : b≠a) :
    14*eqs E a b+2*eqs (fold E a) a b+6*dir E b+12*census E a b twin=
    2048+6*dir (fold E a) b+12*census E a b solid:=by
  let D:=fold E a
  have val : ∀ x y u v : Bool, let z:=(x,y,u,v);let r:=invert z
    14*corners equal z+2*corners equal r+6*corners second z+48*twin z=
    32+6*corners second r+48*solid z:=by decide +kernel
  have t (x:Nat): 14*corners equal (shape E a b x)+2*corners equal (shape D a b x)+
      6*corners second (shape E a b x)+48*twin (shape E a b x)=
      32+6*corners second (shape D a b x)+48*solid (shape E a b x):=by
    unfold D
    rw [inverted E s a b ne]
    exact val _ _ _ _
  have h:=totalCong V _ _ (fun x _=>t x)
  simp only [add,scale,const] at h
  change 14*census E a b (corners equal)+2*census D a b (corners equal)+
      6*census E a b (corners second)+48*census E a b twin=
      8192+6*census D a b (corners second)+48*census E a b solid at h
  have f:steady D:=stay E s a
  rw [around E s,around D f,around E s,around D f] at h
  change 14*(4*eqs E a b)+2*(4*eqs D a b)+6*(4*dir E b)+48*census E a b twin=
      8192+6*(4*dir D b)+48*census E a b solid at h
  unfold D at h
  omega
end Fold75
end

-- phase75/Degree75.lean
section
namespace Degree75
open Core75 Fold75
set_option maxHeartbeats 3200000
set_option maxRecDepth 6200

def box (f : Axis→Axis→Nat):=total axes fun a=>total axes (f a)
def atV (E : Lab) (x : Nat):=total axes fun i=>(E x i).toNat
def charge (d : Nat):=(d-5)*(d-6)/2+(5-d)*(6-d)/2
def Q (E : Lab):=total V fun x=>charge (atV E x)
def totD (E : Lab):=total axes (dir E)
def gross (E : Lab):=box (eqs E)
theorem axLen : axes.length=8:=rfl
theorem vLen : V.length=256:=rfl

theorem splitCount (f : Axis→Bool) :
    total axes (fun i=>(f i).toNat)+total axes (fun i=>(!(f i)).toNat)=8:=by
  rw [←add]
  have e: (fun i=>(f i).toNat+(!(f i)).toNat)=(fun _=>1):=by
    funext i;cases f i <;> rfl
  rw [e,const,axLen]

theorem vertex (E : Lab) (x : Nat) :
    box (fun a b=>equal (E x a) (E x b))=6*atV E x+4+4*charge (atV E x):=by
  let p:=atV E x
  let n:=total axes fun i=>(!(E x i)).toNat
  have h:p+n=8:=splitCount (E x)
  have part (a : Axis) : total axes (fun b=>equal (E x a) (E x b))=
      p*(E x a).toNat+n*(!(E x a)).toNat:=by
    cases e:E x a
    · simp [n,equal]
    · simp [p,atV,equal]
  unfold box
  simp only [part,add,scale]
  change p*p+n*n=6*p+4+4*charge p
  have aux : ∀ z : Fin 9,z.val*z.val+(8-z.val)*(8-z.val)=6*z.val+4+4*charge z.val:=by
    decide +kernel
  have q:=aux ⟨p,by omega⟩
  rw [show n=8-p by omega]
  exact q

theorem swapBox (f : Nat→Axis→Axis→Nat):
    box (fun a b=>total V fun x=>f x a b)=total V (fun x=>box (f x)):=by
  unfold box
  have u (a:Axis): total axes (fun b=>total V fun x=>f x a b)=
      total V fun x=>total axes (f x a):=swapTotals _ _ _
  simp only [u]
  rw [swapTotals]
theorem countV (E : Lab) : totD E=total V (atV E):=by
  unfold totD atV dir
  rw [swapTotals]
theorem countG (g : Graph) : totD (on g)=2*edgeCount g:=(countV _).trans (handshake g)

theorem measured (E : Lab) : gross E=6*totD E+1024+4*Q E:=by
  unfold gross eqs
  rw [swapBox (fun x a b=>equal (E x a) (E x b))]
  simp only [vertex,add,scale,const,vLen,countV,Q]
end Degree75
end

-- phase75/Balance75.lean
section
namespace Balance75
open Core75 Fold75 Degree75
set_option maxHeartbeats 3500000
set_option maxRecDepth 8100

abbrev Tile:=Axis→Axis→Nat
def hor (k : Axis) (f : Tile) : Tile:= fun a b =>
  if a=k ∨ b=k ∨ a=b then 0 else f a b
def ver (k : Axis) (f : Axis→Nat) : Tile:=fun a b=>
  (if a=k then (if b=k then 0 else f b) else 0)+
  (if b=k then (if a=k then 0 else f a) else 0)
def horFaces (E : Lab) (k : Axis) (f : Shape→Nat):=
  box (hor k (fun a b=>census E a b f))
def verFaces (E : Lab) (k : Axis) (f : Shape→Nat):=
  box (ver k (fun b=>census E k b f))

theorem plus (f g : Tile) : box (fun a b=>f a b+g a b)=box f+box g:=by
  simp only [box,add]
theorem times (j : Nat) (f : Tile) : box (fun a b=>j*f a b)=j*box f:=by
  simp only [box,scale]
theorem sym (E : Lab) (a b : Axis): eqs E a b=eqs E b a:=by
  unfold eqs
  apply totalCong;intro x _
  cases E x a <;> cases E x b <;> rfl
theorem diag (E : Lab) (a : Axis):eqs E a a=256:=by simp [eqs,equal,const,vLen]

theorem verCount (f : Axis→Nat) (k : Axis):
    box (ver k f)+2*f k=2*total axes f:=by
  have h:∀ k:Axis,k∈axes:=by decide +kernel
  have n:axes.Nodup:=by decide +kernel
  let q:=fun i=>if i=k then 0 else f i
  have p:total axes q+f k=total axes f:=by
    have v:=pick axes n k f
    rw [if_pos (h k)] at v
    rw [←v,←add]
    apply totalCong;intro x _;by_cases b:x=k <;>simp [q,b]
  have v (a:Axis):total axes (fun b=> if b=k then q a else 0)=q a:=by
    rw [pick axes n k,if_pos (h k)]
  unfold ver box
  change total axes (fun a=>total axes fun b=>(if a=k then q b else 0)+(if b=k then q a else 0))+2*f k=_
  simp only [add]
  rw [swapTotals axes axes (fun a b=>if a=k then q b else 0)]
  simp only [v]
  change total axes q+total axes q+2*f k=_
  omega

def base (a b : Axis):=if a=b then 4096 else 2048
def hf (E : Lab) (k : Axis) (u : Shape→Nat):=hor k (fun a b=>census E a b u)
def vf (E : Lab) (k : Axis) (u : Shape→Nat):=ver k (fun b=>census E k b u)

theorem tile (E : Lab) (s : steady E) (k a b : Axis):
    let D:=fold E k
    14*eqs E a b+2*eqs D a b+7*hf E k dn a b+hf D k dn a b+12*vf E k twin a b+6*ver k (dir E) a b=
    base a b+7*hf E k up a b+hf D k up a b+12*vf E k solid a b+6*ver k (dir D) a b:=by
  dsimp only
  by_cases ab:a=b
  · subst b
    by_cases e:a=k <;>simp [diag,hf,vf,hor,ver,base,e]
  by_cases ak:a=k
  · subst a
    have t:=normal E s k b (Ne.symm ab)
    simp [hf,vf,ver,hor,base,ab,Ne.symm ab]
    omega
  by_cases bk:b=k
  · subst b
    have t:=normal E s k a ak
    rw [sym E a k,sym (fold E k) a k]
    simp [hf,vf,ver,hor,base,ak]
    omega
  have t:=score E s a b
  have z:=score (fold E k) (stay E s k) a b
  simp [hf,vf,hor,ver,base,ak,bk,ab]
  omega

theorem raw (E : Lab) (s : steady E) (k : Axis):
    let D:=fold E k
    96*totD E+56*Q E+8*Q D+7*horFaces E k dn+horFaces D k dn+12*verFaces E k twin=
    131072+7*horFaces E k up+horFaces D k up+12*verFaces E k solid:=by
  let D:=fold E k
  have cong (f g : Tile) (ok:∀ a b,f a b=g a b):box f=box g:=
    congrArg box (funext fun a=>funext (ok a))
  have e:=cong _ _ (tile E s k)
  simp only [plus,times] at e
  change 14*gross E+2*gross D+7*horFaces E k dn+horFaces D k dn+
     12*verFaces E k twin+6*box (ver k (dir E))=
     box base+7*horFaces E k up+horFaces D k up+12*verFaces E k solid+6*box (ver k (dir D)) at e
  have b:box base=147456:=by decide +kernel
  have v:=verCount (dir E) k
  have u:=verCount (dir D) k
  have x:dir E k=dir D k:=by simp [D,dir,fold]
  rw [measured,measured,b] at e
  change _+_=2*totD E at v
  change _+_=2*totD D at u
  dsimp only
  unfold D at *
  omega

theorem identity (g : Graph) (k : Axis) :
    let E:=on g
    let D:=fold E k
    192*edgeCount g+56*Q E+8*Q D+7*horFaces E k dn+horFaces D k dn+12*verFaces E k twin=
    131072+7*horFaces E k up+horFaces D k up+12*verFaces E k solid:=by
  have h:=raw (on g) (same g) k
  dsimp only at *
  rw [countG] at h
  omega
end Balance75
end

-- phase75/Bound75.lean
section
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

end Bound75
end

-- phase75/Gauge75.lean
section
namespace Gauge75
open Core75 Fold75 Bound75
set_option maxRecDepth 8000
set_option maxHeartbeats 3800000

def shade (x : Nat) : Nat→Bool
  | 0=>false
  | y+1=>shade x y ^^ x.testBit y

theorem shift (x : Nat) (a : Axis) (t : Nat) :
    shade (step x a) t = (shade x t ^^ decide (a.val<t)):=by
  induction t with
  | zero=>simp [shade]
  | succ t ih=>
    rw [shade,ih,shade]
    simp only [step,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases y:a.val<t
    · have p:a.val≠t:=by omega
      have q:a.val<t+1:=by omega
      simp [y,p,q]
    · by_cases p:a.val=t
      · subst t;simp
      · have q:¬a.val<t+1:=by omega
        simp [y,p,q]

def labels (b : Nat→Bool) (x : Nat) (i : Axis):=
  shade x i.val ^^ b x ^^ b (step x i)

theorem proper (b : Nat→Bool):steady (labels b):=by
  intro x i
  simp only [labels,twice,shift]
  cases b x <;>cases b (step x i) <;>simp

def build (b : Nat→Bool) : Graph:=fun n=>labels b (n/8) ⟨n%8,by omega⟩
theorem encode (b : Nat→Bool) (x : Nat) (i:Axis) :
    on (build b) x i=labels b x i:=by
  have hi:=i.isLt
  have t:addr x i / 8=min x (step x i):=by unfold addr;omega
  have v:(⟨addr x i %8,by omega⟩:Axis)=i:=by apply Fin.ext;unfold addr;dsimp;omega
  unfold on build
  rw [t,v]
  by_cases p:x≤step x i
  · rw [Nat.min_eq_left p]
  · rw [Nat.min_eq_right (by omega)];exact proper b _ _

theorem odd (b : Nat→Bool) (x:Nat) (a c:Axis) (ac:a≠c) :
    even (shape (on (build b)) a c x)=false:=by
  have z:∀ i j p q r s f : Bool,even
      (i ^^ p ^^ q,i ^^ f ^^ r ^^ s,j ^^ p ^^ r,j ^^ (!f) ^^ q ^^ s)=false:=by
    decide +kernel
  have w:decide (a.val<c.val)= !(decide (c.val<a.val)):=by
    have n:a.val≠c.val:=fun t=>ac (Fin.ext t)
    by_cases t:a.val<c.val
    · have h:¬c.val<a.val:=by omega
      simp [t,h]
    · have h:c.val<a.val:=by omega
      simp [t,h]
  simp only [shape,encode,labels,shift,commute x c a,w]
  exact z _ _ _ _ _ _ _

theorem good (b : Nat→Bool) : free (build b) ∧ ∀ k,oddShores (build b) k:=by
  refine ⟨?_,fun _ x _ a c ac _ _=>odd b x a c ac⟩
  intro x _ a c ac v
  have h:=odd b x a c ac
  simp [even,shape,v.1,v.2.1,v.2.2.1,v.2.2.2] at h
end Gauge75
end

-- phase75/Witness75.lean
section
namespace Witness75
open Core75 Fold75 Bound75 Gauge75
set_option maxRecDepth 36000
set_option maxHeartbeats 0

/-- Gauge extracted from the original edge list by witness75.py. -/
def word : Nat := 0xb03b3e56c1a95e45e61a5454abc4c4ad99b6a15ea1c0b69b2be3a9ca4a565eb6
def graph := build word.testBit

theorem size : edgeCount graph=682:=by
  unfold edgeCount graph
  simp only [encode]
  decide +kernel

theorem sharp (k : Axis) :
    (∀ g,free g→oddShores g k→edgeCount g≤682) ∧
    ∃ g,free g ∧ oddShores g k ∧ edgeCount g=682:=by
  obtain ⟨ok,odd⟩:=good word.testBit
  exact ⟨fun g f h=>twoOdd g f k h,graph,ok,odd k,size⟩
end Witness75
end

-- phase75/Repair75.lean
section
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
end Repair75
end

-- phase75/Sites75.lean
section
namespace Sites75
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500

theorem pair (l : List α) [DecidableEq α] (nd:l.Nodup) (x y:α)
    (hx:x∈l) (hy:y∈l) (ne:x≠y) (f:α→Nat): f x+f y≤total l f:=by
  have z:=totalLe l (fun t=>(if t=x then f t else 0)+(if t=y then f t else 0)) f
    (by intro w _;by_cases e:w=x <;>by_cases t:w=y <;>simp_all)
  simpa only [add,pick l nd,if_pos hx,if_pos hy] using z

theorem one (l : List α) [DecidableEq α] (nd:l.Nodup) (x:α)
    (hx:x∈l) (f:α→Nat): f x≤total l f:=by
  have z:=totalLe l (fun t=>if t=x then f t else 0) f
    (by intro w _; by_cases h:w=x <;> simp [h])
  simpa only [pick l nd,if_pos hx] using z

theorem member : ∀ a:Axis,a∈axes :=by decide +kernel
theorem nodup : axes.Nodup :=by decide +kernel

theorem inject (x:Nat) (i j:Axis) (e:step x i=step x j):i=j:=by
  have p:=congrArg (fun t=>x ^^^ t) e
  simp [step,←Nat.xor_assoc] at p
  have q:∀ i j:Axis,2^i.val=2^j.val→i=j:=by decide +kernel
  exact q i j p
theorem stepNe (x:Nat) (i:Axis):x≠step x i:=by
  intro h
  have q:=congrArg (fun t=>t.testBit i.val) h
  cases e:x.testBit i.val <;>simp [step,Nat.testBit_xor,Nat.testBit_two_pow,e] at q

theorem gather (f:Nat→Nat) (x:Nat) (hx:x∈V):
    total axes (fun j=>f (step x j))≤total V f:=by
  let M:=fun (j:Axis) y=>if y=step x j then f y else 0
  have p (j:Axis):total V (M j)=f (step x j):=by
    unfold M;rw [pick V List.nodup_range,if_pos (small x j hx)]
  rw [←totalCong axes _ _ (fun j _=>p j),swapTotals]
  apply totalLe;intro y _
  by_cases hit:∃j,y=step x j
  · obtain ⟨i,e⟩:=hit
    have q(j:Axis):(y=step x j)=(j=i):=by
      apply propext
      exact ⟨fun u=>inject x j i (u.symm.trans e), fun t=>by rw [t];exact e⟩
    simp only [M,q]
    rw [pick axes nodup i,if_pos (member i)]; exact Nat.le_refl _
  · have a(j:Axis):y≠step x j:=fun p=>hit ⟨j,p⟩
    simp [M,a,const]

def skip (f:Axis→Nat) (i:Axis):=total axes fun j=>if j=i then 0 else f j
theorem off (f:Axis→Nat) (i:Axis):skip f i+f i=total axes f:=by
  have e:=pick axes nodup i f
  rw [if_pos (member i)] at e
  unfold skip
  rw [←e,←add];apply totalCong;intro j _;by_cases h:j=i <;>simp [h]

theorem source (g r:Graph) (k:Axis) (keep:agrees g r k) (z:0<delta r g):
    ∃ x∈V,∃ a,a≠k ∧ on g x a=true ∧ on r x a=false:=by
  apply Classical.byContradiction
  intro no
  have p(x:Nat)(hx:x∈V)(a:Axis):on (extras r g) x a=false:=by
    change (on g x a && !on r x a)=false
    cases h:on g x a <;>cases u:on r x a <;>try rfl
    by_cases e:a=k
    · subst a;have t:=keep x hx;simp_all
    · exact (no ⟨x,hx,a,e,h,u⟩).elim
  have empty(a:Axis):dir (on (extras r g)) a=0:=by
    have u:=totalCong V _ (fun _=>0) (fun x hx=>congrArg Bool.toNat (p x hx a))
    simpa only [const,Nat.mul_zero,dir]using u
  have w:totD (on (extras r g))=0:=by
    unfold totD
    rw [show dir (on (extras r g))=(fun _=>0) from funext empty,const]
    simp
  have t:totD (on (extras r g))=2*delta r g:=countG _
  omega

theorem costTwin (E:Lab) (s:steady E) (k a:Axis) (ne:a≠k) (x:Nat) (hx:x∈V):
    4*twin (shape E k a x)≤verFaces E k twin:=by
  have eq:twin (shape E k a (step x a))=twin (shape E k a x):=by
    have u:E (step (step x a) k) a=E (step x k) a:=by rw [commute,s]
    simp only [twin,shape,u,s x a,twice]
    rw [Bool.and_comm (E (step x a) k)]
  have q:=pair V List.nodup_range x (step x a) hx (small x a hx) (stepNe x a)
    (fun y=>twin (shape E k a y))
  rw [eq] at q
  let F:=fun i=>census E k i twin
  change _+_≤F a at q
  have h:=pair axes nodup a k (member a) (member k) ne F
  have b:=verCount F k
  change _≤box (ver k F)
  omega
end Sites75
end

-- phase76/Edge76.lean
section

namespace Edge76
open Core75 Fold75 Degree75 Sites75
set_option maxHeartbeats 1400000
abbrev Key:= Axis × Nat
def slot (x:Nat) (i:Axis) : Key:=(i,if x.testBit i.val then step x i else x)
def lower (d:Axis):=V.filter fun x=> !x.testBit d.val
def valid (e:Key):=e.2∈lower e.1
def value (g:Graph) (e:Key):=on g e.2 e.1
def w (g:Graph) (e:Key):=(value g e).toNat
def sum (f:Key→Nat):=total axes fun i=>total (lower i) fun x=>f (i,x)
theorem mass (g:Graph):sum (w g)=edgeCount g:=rfl
theorem bit (x:Nat) (i:Axis):(step x i).testBit i.val= !(x.testBit i.val):=by
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow]
theorem stay (x:Nat) (i d:Axis) (ne:i≠d):(step x i).testBit d.val=x.testBit d.val:=by
  have e:i.val≠d.val:=fun z=>ne (Fin.ext z)
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow,e]
theorem get (g:Graph) (x:Nat) (i:Axis) : value g (slot x i)=on g x i:=by
  cases h:x.testBit i.val <;>simp [value,slot,h,same]
theorem ends (x:Nat) (i:Axis) : slot (step x i) i=slot x i:=by
  cases h:x.testBit i.val <;>simp [slot,bit,h,twice]
theorem good (x:Nat) (i:Axis) (v:x∈V):valid (slot x i):=by
  cases h:x.testBit i.val <;>simp [valid,slot,lower,bit,h,v,small x i v]
theorem site (p:Key) (h:valid p):p.2∈V:=(List.mem_filter.mp h).1
theorem home (p:Key) (h:valid p):slot p.2 p.1=p:=by
  obtain ⟨i,x⟩:=p
  have e:x.testBit i.val=false:=by simpa using (List.mem_filter.mp h).2
  simp [slot,e]
theorem points (x y:Nat) (i j:Axis) (z:slot x i=slot y j):
    i=j ∧ (x=y ∨ step x i=y):=by
  have e:i=j:=congrArg Prod.fst z
  subst j
  have a:=congrArg Prod.snd z
  cases p:x.testBit i.val <;>cases q:y.testBit i.val <;>simp [slot,p,q] at a
  · exact ⟨rfl,.inl a⟩
  · exact ⟨rfl,.inr (by rw [a,twice])⟩
  · exact ⟨rfl,.inr a⟩
  · exact ⟨rfl,.inl (by rw [←twice x i,a,twice])⟩

theorem plus (f g:Key→Nat):sum (fun t=>f t+g t)=sum f+sum g:=by simp only [sum,add]
theorem le (f g:Key→Nat) (h:∀ e,valid e → f e ≤ g e):sum f≤sum g:=by
  apply totalLe; intro i _
  apply totalLe; intro x hx;exact h (i,x) hx
theorem eq (f g:Key→Nat) (h:∀ e,valid e → f e=g e):sum f=sum g:=by
  apply totalCong;intro i _
  apply totalCong;intro x hx;exact h (i,x) hx

def single (e:Key) (n:Nat) : Key→Nat:=fun p=>if p=e then n else 0
theorem singles (e:Key) (v:valid e) (n:Nat):sum (single e n)=n:=by
  obtain ⟨i,x⟩:=e
  have u (a:Axis) : total (lower a) (fun b=>single (i,x) n (a,b))= if a=i then n else 0:=by
    by_cases t:a=i
    · subst a
      simp only [single,Prod.mk.injEq,true_and,if_true]
      have nd:(lower i).Nodup:=List.nodup_range.filter _
      change x∈lower i at v
      rw [pick _ nd x,if_pos v]
    · simp [single,t,const]
  unfold sum; simp only [u]
  rw [pick axes nodup i,if_pos (member i)]
theorem pair (a b:Key) (u:valid a) (v:valid b) (diff:a≠b) (f:Key→Nat):f a+f b≤sum f:=by
  have t:=le (fun x=>single a (f a) x+single b (f b) x) f
    (by intro t _; by_cases p:t=a <;>by_cases q:t=b <;>simp_all [single])
  rwa [plus,singles a u,singles b v] at t
theorem second (g:Graph) (e:Key) (v:valid e) (size:2≤edgeCount g):
    ∃ t,valid t ∧ t≠e ∧ value g t=true:=by
  apply Classical.byContradiction
  intro no
  have s:=le (w g) (single e 1) (by
    intro t z
    by_cases p:t=e
    · subst t;cases x:value g e <;>simp [single,w,x]
    · have u:value g t=false:=by
        cases h:value g t
        · rfl
        · exact (no ⟨t,z,p,h⟩).elim
      simp [w,u])
  rw [singles e v,mass] at s
  omega

theorem double (f:Key→Nat) :
    total axes (fun i=>total V fun x=>f (slot x i))=2*sum f:=by
  unfold sum
  rw [←scale];apply totalCong;intro i _
  unfold lower;rw [filtered]
  let F:=fun x=>if !x.testBit i.val then f (i,x) else 0
  have p:total V (fun x=>f (slot x i))=total V F + total V (fun x=>F (step x i)):=by
    rw [←add];apply totalCong;intro x _
    cases h:x.testBit i.val <;>simp [F,slot,bit,h]
  rw [repeatSum] at p
  change _=2*total V F
  omega
end Edge76
end

-- phase76/Budget76.lean
section
namespace Budget76
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

def TT (r:Graph) (k:Axis) (e:Key):= on r e.2 k && on r (step e.2 e.1) k
theorem tt (r:Graph) (k:Axis) (x:Nat) (a:Axis):
    TT r k (slot x a) = (on r x k && on r (step x a) k):=by
  cases h:x.testBit a.val <;>simp [TT,slot,h,twice,Bool.and_comm]

def yes (r:Graph) (k:Axis) (q:Graph) (e:Key):= (TT r k e && value q e).toNat
def uncharged (g r:Graph) (k:Axis) (e:Key):= (!(TT r k e) && value (extras g r) e).toNat
def waste (g r:Graph) (k:Axis):=sum (uncharged g r k)+sum (yes r k (extras r g))

theorem plusYes (g r:Graph) (k:Axis):
    sum (yes r k (extras g r))+sum (uncharged g r k)=delta g r:=by
  change _+_=sum (w (extras g r))
  rw [←Edge76.plus]
  apply Edge76.eq;intro t _
  unfold uncharged yes
  change _= (value (extras g r) t).toNat
  cases TT r k t <;>simp

def count (u:Key→Nat) (i:Axis):=total V fun x=>u (slot x i)
theorem extra (a b:Graph) (x:Nat) (i:Axis):
    on (extras a b) x i=(on b x i && !on a x i):=rfl

theorem accounting (g r:Graph) (sq:free g) (k:Axis) (keep:agrees g r k):
    verFaces (on r) k solid + 8*waste g r k ≤ verFaces (on r) k twin + 8*delta g r:=by
  let A:=yes r k (extras g r)
  let R:=yes r k (extras r g)
  have point (j:Axis) (ne:j≠k) (x:Nat) (hx:x∈V):
      solid (shape (on r) k j x)+R (slot x j)+R (slot (step x k) j) ≤
      twin (shape (on r) k j x)+A (slot x j)+A (slot (step x k) j):=by
    have t:on r (step (step x k) j) k=on r (step x j) k:=by rw [commute,same]
    have z:=noSolid g sq k j (Ne.symm ne) x hx
    unfold shape at z
    rw [←keep x hx,←keep _ (small x j hx)] at z
    have f:∀u v a b c d:Bool,solid (u,v,a,b)=0 →
        solid (u,v,c,d)+((u&&v)&&(a&& !c)).toNat+((u&&v)&&(b&& !d)).toNat≤
        twin (u,v,c,d)+((u&&v)&&(c&& !a)).toNat+((u&&v)&&(d&& !b)).toNat:=by decide +kernel
    simp only [A,R,yes,shape,tt,get,extra,t,same]
    exact f _ _ _ _ _ _ z
  have q(j:Axis)(ne:j≠k):
      census (on r) k j solid+2*count R j≤census (on r) k j twin+2*count A j:=by
    have w:=totalLe V _ _ (point j ne)
    simp only [add] at w
    rw [repeatSum (fun x=>R (slot x j)) k,repeatSum (fun x=>A (slot x j)) k] at w
    change census (on r) k j solid+count R j+count R j≤census (on r) k j twin+count A j+count A j at w
    omega
  have p (a b:Axis):
      vf (on r) k solid a b + 2*ver k (count R) a b ≤
      vf (on r) k twin a b + 2*ver k (count A) a b :=by
    by_cases u:a=k <;>by_cases v:b=k <;>simp [vf,ver,u,v,q]
  have z:=monoBox _ _ p
  simp only [Balance75.plus,times] at z
  change verFaces (on r) k solid+2*box (ver k (count R)) ≤ verFaces (on r) k twin+2*box (ver k (count A)) at z
  have h:=verCount (count R) k
  have i:=verCount (count A) k
  have j:count R k=0:=by
    have f(x:Nat)(hx:x∈V):R (slot x k)=0:=by
      simp [R,yes,get,extra,keep x hx]
    unfold count;rw [totalCong _ _ (fun _=>0) f,const];simp
  have a:total axes (count A)=2*sum A:=double _
  have b:total axes (count R)=2*sum R:=double _
  have c:sum A+sum (uncharged g r k)=delta g r:=plusYes _ _ _
  change _+8*(sum (uncharged g r k)+sum R)≤_
  omega

theorem cost (g r:Graph) (sq:free g) (k:Axis) (keep:agrees g r k) (odd:oddShores r k):
    24*edgeCount g+12*delta g r+7*Q (on r)+Q (fold (on r) k)+
      12*waste g r k ≤16384+24*delta r g:=by
  have e:=identity r k
  have z:=accounting g r sq k keep
  have h:=oddFold r k odd
  have l:=difference g r
  dsimp only at e
  omega

end Budget76
end

-- phase77/five/Payers77.lean
section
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

end

-- phase76/geometry/Geometry76.lean
section
namespace Geometry76
open Core75 Fold75 Bound75 Edge76
set_option maxHeartbeats 900000
def pays (K:Graph)(k:Axis)(x:Nat)(i d:Axis)(a:Key):Prop:=
  d≠k ∧ d≠i ∧ on K x d=true ∧ on K (step x i) d=true ∧ on K (step x d) i=true ∧
  (a=slot x d ∨ a=slot (step x d) i)

theorem back {x y:Nat}{d:Axis}(e:step x d=y):step y d=x:=by rw [←e,twice]
theorem different (x:Nat)(a:Axis): step x a≠x:=by
  intro h
  have z:=bit x a
  rw [h] at z
  cases b:x.testBit a.val <;> simp [b] at z
theorem one {x:Nat}{a b:Axis}(e:step x a=step x b):a=b:=by
  by_cases t:a=b
  · exact t
  have z:=bit x a
  rw [e,stay _ _ _ (Ne.symm t)] at z
  cases h:x.testBit a.val <;> simp [h] at z
theorem diagonal {x:Nat}{a b c:Axis}(ab:a≠b)(e:step (step x a) b=step x c):False:=by
  by_cases t:c=a
  · exact different (step x a) b (by simpa [t] using e)
  have z:=congrArg (fun y:Nat=>y.testBit a.val) e
  simp only [stay _ _ _ (Ne.symm ab),bit,stay _ _ _ t] at z
  cases h:x.testBit a.val <;>simp [h] at z
theorem diamond {x:Nat}{a b c d:Axis}(ab:a≠b)(ac:a≠c)
    (e:step (step x a) b=step (step x c) d):a=d ∧ b=c:=by
  have t:d=a:=by
    by_cases s:d=a
    · exact s
    have z:=congrArg (fun y:Nat=>y.testBit a.val) e
    simp only [stay _ _ _ (Ne.symm ab),bit,stay _ _ _ s,stay _ _ _ (Ne.symm ac)] at z
    cases h:x.testBit a.val <;>simp [h] at z
  rw [t,commute x a b] at e
  exact ⟨t.symm,one (by rw [←twice (step x b) a,e,twice])⟩

theorem common {K:Graph}{k:Axis}{x z:Nat}{i d f:Axis}{a:Key}
    (ne:x≠z)(off:on K z i=false)
    (p:pays K k x i d a)(q:pays K k z i f a):
    step x d=step z f ∨ step x d=step (step z i) f:=by
  obtain ⟨_,di,_,_,onx,h⟩:=p
  obtain ⟨_,fi,_,_,_,u⟩:=q
  rcases h with h|h <;>rcases u with u|u
  all_goals have v:=points _ _ _ _ (h.symm.trans u)
  · rcases v.2 with t|t
    · exact (ne t).elim
    · rw [t,off] at onx;contradiction
  · exact (di v.1).elim
  · exact (fi v.1.symm).elim
  · rcases v.2 with e|e
    · exact .inl e
    · exact .inr ((back e).symm.trans (commute z f i))
theorem sameBit {x z:Nat}{i d f:Axis}(di:d≠i)(fi:f≠i)(e:step x d=step z f):
    x.testBit i.val=z.testBit i.val:=by rw [←stay x d i di, e,stay _ _ _ fi]
theorem side {K:Graph}{k:Axis}{x z:Nat}{i d f:Axis}{a:Key}
    (ne:x≠z)(off:on K z i=false)
    (p:pays K k x i d a)(q:pays K k z i f a):
    let t:=if x.testBit i.val=z.testBit i.val then z else step z i
    step x d=step t f ∧ on K t f=true:=by
  dsimp only
  rcases common ne off p q with h|h
  · rw [if_pos (sameBit p.2.1 q.2.1 h)]
    exact ⟨h,q.2.2.1⟩
  · have v:=sameBit p.2.1 q.2.1 h
    rw [bit] at v
    have w:x.testBit i.val≠z.testBit i.val:=by
      rw [v];cases z.testBit i.val <;> decide
    rw [if_neg w]
    exact ⟨h,q.2.2.2.1⟩
theorem parallel {K:Graph}{k:Axis}{x z:Nat}{i d e f l:Axis}{a b:Key}
    (loc:x<256)(neq:x≠z)(other:x≠step z i)(off:on K z i=false)
    (odd:oddShores K k)(de:d≠e)
    (p:pays K k x i d a)(q:pays K k z i f a)
    (r:pays K k x i e b)(s:pays K k z i l b):False:=by
  let t:=if x.testBit i.val=z.testBit i.val then z else step z i
  have ne:x≠t:=by unfold t;split <;>assumption
  have h:step x d=step t f ∧ on K t f=true:=side neq off p q
  have j:step x e=step t l ∧ on K t l=true:=side neq off r s
  have df:d≠f:=by
    intro eq
    have w:=back h.1
    rw [eq,twice] at w
    exact ne w.symm
  have u:step (step x d) f=step (step x e) l:=by rw [h.1,j.1,twice,twice]
  obtain ⟨d1,e1⟩:=diamond df de u
  subst f
  subst l
  have w:=odd x loc d e de p.1 r.1
  have ha:on K (step x d) e=true:=by rw [h.1,same,h.2]
  have hb:on K (step x e) d=true:=by rw [j.1,same,j.2]
  simp [even,shape,p.2.2.1,r.2.2.1,ha,hb] at w

def mixed (x z:Nat)(j f:Axis)(a:Key):Prop:=
  a=slot x j ∧ (step z f=x ∨ step z f=step x j)

theorem classify {K:Graph}{k:Axis}{x z:Nat}{i j d f:Axis}{a:Key}
    (ne:x≠z)(ij:i≠j)(p:pays K k x i d a)(q:pays K k z j f a):
    (step x d=z ∧ step z f=x) ∨ mixed x z j f a ∨ mixed z x i d a:=by
  rcases p.2.2.2.2.2 with h|h <;>rcases q.2.2.2.2.2 with u|u
  · obtain ⟨t,v|v⟩:=points _ _ _ _ (h.symm.trans u)
    · exact (ne v).elim
    · exact .inl ⟨v,by rw [←t,back v]⟩
  · obtain ⟨t,v⟩:=points _ _ _ _ (h.symm.trans u)
    subst d
    exact .inr (.inl ⟨h,v.imp Eq.symm Eq.symm⟩)
  · obtain ⟨t,v⟩:=points _ _ _ _ (u.symm.trans h)
    subst f
    exact .inr (.inr ⟨u,v.imp Eq.symm Eq.symm⟩)
  · exact (ij (points _ _ _ _ (h.symm.trans u)).1).elim

theorem sameBlock {x z:Nat}{d f j:Axis}{b:Key}
    (s:step z d=x)(df:d≠f)(fj:f≠j)(mix:mixed x z j f b):False:=by
  rcases mix.2 with h|h
  · exact df (one (s.trans h.symm))
  · have e:step (step z f) j=step z d:=by rw [h,twice,s]
    exact diagonal fj e

theorem noLink {K:Graph}{k:Axis}{x z:Nat}{i j d e f l:Axis}{b:Key}
    (ne:x≠z)(ij:i≠j)(de:d≠e)(fl:f≠l)
    (r:pays K k x i e b)(s:pays K k z j l b)
    (t:step x d=z ∧ step z f=x):False:=by
  rcases classify ne ij r s with v|v|v
  · exact de (one (t.1.trans v.1.symm))
  · exact sameBlock t.2 fl s.2.1 v
  · exact sameBlock t.1 de r.2.1 v

theorem adjacent {k:Axis}{x z:Nat}{i j d f:Axis}{a b:Key}
    (other:x≠step z j)(end1:step x i≠z)(end2:step x i≠step z j)
    (ij:i≠j)(dk:d≠k)(fk:f≠k)(fj:f≠j)
    (p:mixed x z j f a)(q:mixed z x i d b):
    ∃l,l≠i ∧ l≠j ∧ l≠k ∧ step x l=z:=by
  have deliver (l:Axis)(lk:l≠k)(hx:step x l=z):
      ∃l,l≠i ∧ l≠j ∧ l≠k ∧ step x l=z:=
    ⟨l,fun e=>end1 (e ▸ hx),fun e=>other (back (e ▸ hx)).symm,lk,hx⟩
  rcases p.2 with h|h
  · exact deliver f fk (back h)
  rcases q.2 with u|u
  · exact deliver d dk u
  have eqn:step (step x j) f=step (step x d) i:=by rw [←h,u,twice,twice]
  by_cases jd:j=d
  · subst d
    exact (end2 (by rw [←twice z i,←u,commute (step x j) i j,twice])).elim
  · exact (ij (diamond (Ne.symm fj) jd eqn).1.symm).elim

theorem two {K:Graph}{k:Axis}{x z:Nat}{i j d e f l:Axis}{a b:Key}
    (loc:x<256)(neq:x≠z)(other:x≠step z j)(end1:step x i≠z)(end2:step x i≠step z j)
    (off:on K z j=false)(odd:oddShores K k)(ab:a≠b)(de:d≠e)(fl:f≠l)
    (p:pays K k x i d a)(q:pays K k z j f a)
    (r:pays K k x i e b)(s:pays K k z j l b):
    i≠j ∧ ∃ c,c≠i ∧ c≠j ∧ c≠k ∧ step x c=z ∧
      ((a=slot x j ∧ b=slot z i) ∨ (b=slot x j ∧ a=slot z i)):=by
  have ij:i≠j:=by
    intro eqn
    subst j
    exact parallel loc neq other off odd de p q r s
  refine ⟨ij,?_⟩
  have pa: mixed x z j f a ∨ mixed z x i d a:=by
    cases classify neq ij p q with
    | inl t=>exact (noLink neq ij de fl r s t).elim
    | inr t=>exact t
  have pb: mixed x z j l b ∨ mixed z x i e b:=by
    cases classify neq ij r s with
    | inl t=>exact (noLink neq ij (Ne.symm de) (Ne.symm fl) p q t).elim
    | inr t=>exact t
  rcases pa with h|h <;>rcases pb with u|u
  · exact (ab (h.1.trans u.1.symm)).elim
  · obtain ⟨c,ci,cj,ck,cz⟩:=adjacent other end1 end2 ij r.1 q.1 q.2.1 h u
    exact ⟨c,ci,cj,ck,cz,.inl ⟨h.1,u.1⟩⟩
  · obtain ⟨c,ci,cj,ck,cz⟩:=adjacent other end1 end2 ij p.1 s.1 s.2.1 u h
    exact ⟨c,ci,cj,ck,cz,.inr ⟨u.1,h.1⟩⟩
  · exact (ab (h.1.trans u.1.symm)).elim

theorem noThird {K:Graph}{k:Axis}{x z:Nat}{i j d e f l g h:Axis}{a b c:Key}
    (loc:x<256)(neq:x≠z)(other:x≠step z j)(end1:step x i≠z)(end2:step x i≠step z j)
    (off:on K z j=false)(odd:oddShores K k)(ab:a≠b)(de:d≠e)(fl:f≠l)
    (p:pays K k x i d a)(q:pays K k z j f a)
    (r:pays K k x i e b)(s:pays K k z j l b)
    (ac:a≠c)(dg:d≠g)(fh:f≠h)(v:pays K k x i g c)(w:pays K k z j h c):
    b=c:=by
  obtain ⟨ij,_,_,_,_,_,u⟩:=two loc neq other end1 end2 off odd ab de fl p q r s
  obtain ⟨_,_,_,_,_,_,t⟩:=two loc neq other end1 end2 off odd ac dg fh p q v w
  rcases u with u|u <;>rcases t with t|t
  · exact u.2.trans t.2.symm
  · exact (ab (t.2.trans u.2.symm)).elim
  · exact (ab (t.1.trans u.1.symm)).elim
  · exact u.1.trans t.1.symm
end Geometry76
end

-- phase76/zero/Field76.lean
section
namespace Field76
open Core75 Fold75 Degree75 Bound75 Sites75
set_option maxRecDepth 4800
set_option maxHeartbeats 700000

def H (k:Axis):=axes.filter (fun a=>decide (a≠k))
theorem HM {k a:Axis}:a∈H k ↔ a≠k:=by simp [H,member]
theorem HL (k:Axis):(H k).length=7:=by
  have u:∀ k:Axis,(H k).length=7:=by decide +kernel
  exact u k
theorem HN (k:Axis):(H k).Nodup:=List.filter_sublist.nodup nodup

def degH (E:Lab)(k:Axis)(x:Nat):=total (H k) (fun a=>(E x a).toNat)
def lack (E:Lab)(k:Axis)(x:Nat):=total (H k) (fun a=>(!E x a).toNat)
theorem missing (E:Lab)(k:Axis)(x:Nat):lack E k x+degH E k x=7:=by
  unfold lack degH
  rw [←add]
  have z:=totalCong (H k) (fun a=>(!E x a).toNat+(E x a).toNat)
    (fun _=>1) (by intro a _; dsimp only;cases E x a <;>rfl)
  rw [z,const,HL]
theorem HV (E:Lab)(k:Axis)(x:Nat):degH E k x+(E x k).toNat=atV E x:=by
  have h:=off (fun a=>(E x a).toNat) k
  unfold degH H
  rw [filtered]
  have v:total axes (fun a=>if decide (a≠k) then (E x a).toNat else 0)=skip (fun a=>(E x a).toNat) k:=by
    apply totalCong;intro a _;by_cases c:a=k <;>simp [c]
  rw [v];exact h

def Odd (E:Lab)(k:Axis)(x:Nat):=∀a∈H k,∀b∈H k,a≠b→even (shape E a b x)=false
def value (E:Lab)(k:Axis)(x:Nat)(a:Axis):=
  if E x a then degH E k (step x a) else lack E k (step x a)

theorem field (E:Lab)(k:Axis)(x:Nat)(st:steady E)(odd:Odd E k x):
    total (H k) (value E k x)=28:=by
  let score:=fun a b=>equal (E x a) (E (step x a) b)
  have eq(a:Axis):total (H k) (score a)=value E k x a:=by
    cases c:E x a <;>simp [value,c,degH,lack,score,equal]
  have v(a:Axis)(ha:a∈H k)(b:Axis)(hb:b∈H k):
      score a b+score b a=1+(if b=a then 1 else 0):=by
    by_cases e:b=a
    · subst b;simp [score,equal,st x a]
    have z:∀ p q r t:Bool,even (p,q,r,t)=false → equal p t+equal r q=1:=by decide +kernel
    rw [if_neg e]
    exact z _ _ _ _ (odd a ha b hb (Ne.symm e))
  have m(a:Axis)(ha:a∈H k):total (H k) (score a)+total (H k) (fun b=>score b a)=8:=by
    have t:=totalCong (H k) _ _ (v a ha)
    simpa only [add,const,HL,pick (H k) (HN k),if_pos ha] using t
  have t:=totalCong (H k) _ _ m
  rw [add,const,HL,swapTotals (H k) (H k) (fun a b=>score b a)] at t
  change total (H k) (fun a=>total (H k) (score a))+total (H k) (fun a=>total (H k) (score a))=56 at t
  simp only [eq] at t
  change total (H k) (value E k x)+total (H k) (value E k x)=56 at t
  omega

theorem sublist (f:α→Nat) {a b:List α} (h:a.Sublist b):total a f≤total b f:=by
  induction h with
  | slnil=>exact Nat.le_refl _
  | cons _ _ ih=>simp only [total,List.map_cons,List.sum_cons] at *;omega
  | cons₂ _ _ ih=>simp only [total,List.map_cons,List.sum_cons] at *;omega

def bad (E:Lab)(x:Nat)(d a:Axis):=(!E (step x a) d).toNat
theorem clique (E:Lab)(k:Axis)(x:Nat)(odd:Odd E k x)(i m:Axis)
    (ik:i≠k)(mk:m≠k)(im:i≠m)(S:List Axis)(sub:S.Sublist (H k))
    (side:∀a∈S,a≠i ∧ a≠m ∧ E x a=true):
    2*(total S (bad E x i)+total S (bad E x m)+total S (fun a=>degH E k (step x a)))+
    S.length*S.length≤15*S.length:=by
  let c:=fun a b=>(!E (step x a) b).toNat
  have cov(a:Axis)(ha:a∈S)(b:Axis)(hb:b∈S):
      1 ≤ c a b+c b a+(if b=a then 1 else 0):=by
    by_cases e:b=a
    · rw [if_pos e];omega
    have z:=odd a (sub.subset ha) b (sub.subset hb) (Ne.symm e)
    simp only [shape,(side _ ha).2.2,(side _ hb).2.2] at z
    have t:∀ p q:Bool,even (true,p,true,q)=false → 1≤(!q).toNat+(!p).toNat:=by decide +kernel
    rw [if_neg e];exact t _ _ z
  have n(a:Axis)(ha:a∈S):S.length≤total S (c a)+total S (fun b=>c b a)+1:=by
    have t:=totalLe S _ _ (cov a ha)
    simpa only [const,Nat.mul_one,add,pick S (sub.nodup (HN k)),if_pos ha] using t
  have t:=totalLe S _ _ n
  rw [const,add,add,const,Nat.mul_one,swapTotals S S (fun a b=>c b a)] at t
  change S.length*S.length≤total S (fun a=>total S (c a))+total S (fun a=>total S (c a))+S.length at t
  have row(a:Axis)(_:a∈S):total S (c a)+bad E x i a+bad E x m a+degH E k (step x a)≤7:=by
    let w:=fun b=>if b=i ∨ b=m then 0 else c a b
    have l:=sublist w sub
    have g:total S w=total S (c a):=by
      apply totalCong;intro b hb;simp [w,(side b hb).1,(side b hb).2.1]
    have h(b:Axis):w b+(if b=i then c a b else 0)+(if b=m then c a b else 0)=c a b:=by
      by_cases e:b=i <;>by_cases z:b=m <;>simp_all [w]
    have v:=totalCong (H k) _ _ (fun b _=>h b)
    simp only [add,pick (H k) (HN k),if_pos (HM.mpr ik),if_pos (HM.mpr mk)] at v
    change total (H k) w+bad E x i a+bad E x m a=lack E k (step x a) at v
    have q:=missing E k (step x a)
    omega
  have w:=totalLe S _ _ row
  simp only [add,const] at w
  omega
end Field76

end

-- phase76/next/Sectors76.lean
section
namespace Sectors76
open Core75 Fold75 Degree75 Sites75 Bound75 Field76
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

def wt (x:Nat):=total axes (fun i=>(x.testBit i.val).toNat)
def label (x:Nat):Bool:=decide (wt x%2=1)
def shore (k:Axis)(s:Bool):=V.filter (fun x=>x.testBit k.val==s)
def part (k:Axis)(s b:Bool):=(shore k s).filter (fun x=>label x==b)

theorem bit (x:Nat) (i:Axis):(step x i).testBit i.val= !(x.testBit i.val):=by
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow]
theorem side (x:Nat) (i d:Axis) (ne:i≠d):(step x i).testBit d.val=x.testBit d.val:=by
  have e:i.val≠d.val:=fun z=>ne (Fin.ext z)
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow,e]
theorem other (x:Nat)(i:Axis):label (step x i)=(!label x):=by
  let f:=fun x (a:Axis)=>(Nat.testBit x a.val).toNat
  have g(y:Nat):skip (f y) i+f y i=wt y:=off _ _
  have t:=g x;have v:=g (step x i)
  have h:skip (f (step x i)) i=skip (f x) i:=by
    apply totalCong;intro a _
    by_cases c:a=i
    · simp [c]
    simp [c,f,side x i a (Ne.symm c)]
  rw [h] at v
  have n:f x i+f (step x i) i=1:=by unfold f;rw [bit];cases x.testBit i.val <;>rfl
  unfold label
  by_cases p:wt x%2=1
  · have e:wt (step x i)%2≠1:=by omega
    simp [p,e]
  · have e:wt (step x i)%2=1:=by omega
    simp [p,e]

theorem split (l:List Nat)(p:Nat→Bool)(b:Bool)(f:Nat→Nat):
    total (l.filter (fun x=>p x==b)) f+total (l.filter (fun x=>p x==(!b))) f=total l f:=by
  rw [filtered,filtered,←add];apply totalCong;intro x _;dsimp only
  cases p x <;>cases b <;>simp
theorem splitShore (k:Axis)(s:Bool)(f:Nat→Nat):
    total (shore k s) f+total (shore k (!s)) f=total V f:=split _ _ _ _
theorem splitPart (k:Axis)(s b:Bool)(f:Nat→Nat):
    total (part k s b) f+total (part k s (!b)) f=total (shore k s) f:=split _ _ _ _
theorem partV {k:Axis}{s b:Bool}{x:Nat}(h:x∈part k s b):x∈V:=
  (List.mem_filter.mp (List.mem_filter.mp h).1).1

theorem exchange (k:Axis)(s:Bool)(f:Nat→Nat):
    total (shore k s) (fun x=>f (step x k))=total (shore k (!s)) f:=by
  unfold shore;rw [filtered,filtered,←repeatSum (fun x=>if x.testBit k.val==(!s) then f x else 0) k]
  apply totalCong;intro x _;simp only [bit]
  cases s <;>cases x.testBit k.val <;>rfl
theorem turn (k a:Axis)(s b:Bool)(ak:a≠k)(f:Nat→Nat):
    total (part k s b) (fun x=>f (step x a))=total (part k s (!b)) f:=by
  unfold part shore;rw [filtered,filtered,filtered,filtered,
    ←repeatSum (fun x=>if x.testBit k.val==s then (if label x==(!b) then f x else 0) else 0) a]
  apply totalCong;intro x _;simp only [side x a k ak,other]
  cases b <;>cases label x <;>rfl

theorem length (k:Axis)(s b:Bool):(part k s b).length=64:=by
  have h:=splitShore k s (fun _=>1)
  have t:=exchange k s (fun _=>1)
  have q:=splitPart k s b (fun _=>1)
  have ex:∀k:Axis,∃a:Axis,a≠k:=by
    intro i;by_cases q:i=0
    · subst i;exact ⟨1,by decide⟩
    · exact ⟨0,Ne.symm q⟩
  obtain ⟨a,ak⟩:=ex k
  have m:=turn k a s b ak (fun _=>1)
  simp only [const,vLen] at h t q m
  omega

def matchN (E:Lab)(k:Axis)(x:Nat):=total (H k) (fun a=>equal (E x k) (E x a))
def squares (E:Lab)(k:Axis)(x:Nat):=degH E k x*degH E k x+lack E k x*lack E k x
theorem tally (E:Lab)(k:Axis)(x:Nat):
    4*charge (atV E x)+6*atV E x+3=squares E k x+2*matchN E k x:=by
  have h:=HV E k x
  have n:=missing E k x
  have c:matchN E k x=if E x k then degH E k x else lack E k x:=by
    cases q:E x k <;>simp [matchN,q,degH,lack,equal]
  have iden:∀ (t:Fin 8)(b:Bool),let d:=t.val+b.toNat
      4*charge d+6*d+3=t.val*t.val+(7-t.val)*(7-t.val)+2*(if b then t.val else 7-t.val):=by decide +kernel
  have u:=iden ⟨degH E k x,by omega⟩ (E x k)
  rw [c,←h];unfold squares
  rw [show lack E k x=7-degH E k x by omega]
  exact u

theorem transfer (k:Axis)(s b:Bool)(f:Nat→Axis→Nat):
    total (part k s b) (fun x=>total (H k) (fun i=>f (step x i) i))=
    total (part k s (!b)) (fun x=>total (H k) (f x)):=by
  rw [swapTotals (part k s b),swapTotals (part k s (!b))]
  apply totalCong;intro i hi
  exact turn k i s b (HM.mp hi) (fun x=>f x i)

theorem permDegree (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (degH E k)=total (part k s (!b)) (degH E k):=by
  have q:=transfer k s b (fun x i=>(E x i).toNat)
  unfold steady at st; simp only [st] at q
  exact q

def OddAll (E:Lab)(k:Axis):=∀x∈V,Odd E k x
theorem squareSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E)(o:OddAll E k):
    total (part k s b) (squares E k)=1792:=by
  have point(x:Nat):total (H k) (fun a=>value E k (step x a) a)=squares E k x:=by
    have h(a:Axis):value E k (step x a) a=
        degH E k x*(E x a).toNat+lack E k x*(!E x a).toNat:=by
      simp only [value,st x a,twice]
      cases E x a <;>simp
    simp only [h,add,scale]
    rfl
  have q:=transfer k s b (value E k)
  have v:=totalCong (part k s (!b)) _ _ (fun x hx=>field E k x st (o x (partV hx)))
  rw [v,const,length] at q
  simp only [point] at q
  exact q

theorem matchSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (matchN E k)+
    total (part k s (!b)) (matchN (fold E k) k)=448:=by
  let F:=fold E k
  let c:=fun x a=>equal (F x k) (F x a)
  have z:=transfer k s b c
  change _=total (part k s (!b)) (matchN F k) at z
  change _+total (part k s (!b)) (matchN F k)=448
  rw [←z,←add]
  have w(x:Nat):matchN E k x+total (H k) (fun i=>c (step x i) i)=7:=by
    unfold matchN
    rw [←add]
    have p(a:Axis)(ha:a∈H k):equal (E x k) (E x a)+c (step x a) a=1:=by
      have h:=stay E st k x a
      change F (step x a) a=F x a at h
      unfold c;rw [h]
      simp only [F,fold,if_neg (HM.mp ha),↓reduceIte]
      cases E x k <;>cases E x a <;>cases E (step x a) k <;>rfl
    rw [totalCong _ _ _ p,const,HL]
  simp only [w,const,length]

def sectorQ (E:Lab)(k:Axis)(s b:Bool):=total (part k s b) (fun x=>charge (atV E x))
def shoreQ (E:Lab)(k:Axis)(s:Bool):=total (shore k s) (fun x=>charge (atV E x))
def horiz (E:Lab)(k:Axis)(s:Bool):=total (part k s false) (degH E k)
def joins (E:Lab)(k:Axis)(s:Bool):=total (shore k s) (fun x=>(E x k).toNat)
theorem size (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (degH E k)=horiz E k s:=by
  cases b
  · rfl
  · exact permDegree E k s true st

theorem degreeSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (atV E)+total (part k s (!b)) (atV (fold E k))=
     horiz E k s+horiz (fold E k) k s+joins E k s:=by
  have h(F:Lab)(j:Bool)(t:steady F):total (part k s j) (atV F)=
     horiz F k s+total (part k s j) (fun x=>(F x k).toNat):=by
    have p:=totalCong (part k s j) _ _ (fun x _=>HV F k x)
    rw [add,size _ _ _ _ t] at p
    exact p.symm
  rw [h E b st,h (fold E k) (!b) (stay E st k)]
  have f(x:Nat):fold E k x k=E x k:=by simp [fold]
  simp only [f,joins]
  rw [←splitPart k s b]
  omega

theorem chargeSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E)(o:OddAll E k):
    4*sectorQ E k s b+6*total (part k s b) (atV E)+192=
      1792+2*total (part k s b) (matchN E k):=by
  have p:=totalCong (part k s b) _ _ (fun x _=>tally E k x)
  simp only [add,scale,const,length,squareSum _ _ _ _ st o] at p
  exact p

theorem identity (r:Graph)(k:Axis)(o:oddShores r k)(s b:Bool):
    let E:=on r
    let F:=fold E k
    2*(sectorQ E k s b+sectorQ F k s (!b))+3*(horiz E k s+horiz F k s+joins E k s)=2048:=by
  have od:OddAll (on r) k:=by
    intro x hx a ha b hb ne;exact o x (List.mem_range.mp hx) a b ne (HM.mp ha) (HM.mp hb)
  have fd:OddAll (fold (on r) k) k:=by
    intro x hx a ha b hb ne
    exact (parity (on r) k a b (HM.mp ha) (HM.mp hb) x).trans (od x hx a ha b hb ne)
  have a:=chargeSum (on r) k s b (same r) od
  have c:=chargeSum (fold (on r) k) k s (!b) (stay _ (same r) k) fd
  have n:=matchSum (on r) k s b (same r)
  have d:=degreeSum (on r) k s b (same r)
  dsimp only;omega

theorem bounds (r:Graph)(k:Axis)(o:oddShores r k)(s b:Bool):
    let E:=on r
    let F:=fold E k
    let w:=sectorQ E k s b+sectorQ F k s (!b)
    let q:=shoreQ E k s+shoreQ F k s
    w%3=1 ∧ 1≤w ∧ 2*w=q ∧ q%6=2 ∧ 2≤q:=by
  have a:=identity r k o s b
  have c:=identity r k o s (!b)
  dsimp only at a c ⊢
  rw [Bool.not_not] at c
  have both(E:Lab):sectorQ E k s b+sectorQ E k s (!b)=shoreQ E k s:=
    splitPart _ _ _ _
  have t:=both (on r);have u:=both (fold (on r) k)
  omega

theorem entire (r:Graph)(k:Axis)(o:oddShores r k):
    let n:=Q (on r)+Q (fold (on r) k)
    n%6=4 ∧ 4≤n:=by
  have a:=bounds r k o true true
  have b:=bounds r k o false true
  have both(E:Lab):shoreQ E k true+shoreQ E k false=Q E:=splitShore _ true _
  have t:=both (on r);have u:=both (fold (on r) k)
  dsimp only at a b ⊢
  omega
end Sectors76

end

-- phase77/five/Flat77.lean
section

namespace Payers77.Instance
open Core75 Fold75 Degree75 Budget76 Edge76 Repair75
set_option maxHeartbeats 900000
set_option maxRecDepth 5400

theorem price0 (p:Instance)(q:Q p.E=0)(hx:x∈V):5≤atV p.E x:=by
  have a:=Sites75.one V List.nodup_range x hx (fun v=>charge (atV p.E v))
  change _≤Q p.E at a
  have l:∀d:Fin 5,0<charge d.val:=by decide +kernel
  by_cases h:atV p.E x<5
  · have t:0<charge (atV p.E x):=l ⟨_,h⟩
    omega
  · omega

theorem demand (p:Instance)(q:Q p.E=0)(c:p.cut x i):4+p.nils x i≤p.arms x i+p.cross x i:=by
  have s:=p.sumDeg c
  have a:=p.price0 q c.1
  have b:=p.price0 q (small _ i c.1)
  omega

theorem located (p:Instance)(w:p.W=0)(c:p.cut x i)(v:p.E (step x i) p.k=false)
    (u:p.paid x i e):∃d, Geometry76.pays p.r p.k x i d e ∧ e=p.payer x i d:=by
  have t:=p.zeroBuy w (p.buyPaid c u)
  obtain ⟨d,m,k⟩:=u
  refine ⟨d,⟨m.2.1,m.1,m.2.2.1,m.2.2.2,p.forces c m,?_⟩,k⟩
  have l:=p.aimed x i d;rw [←k] at l
  rcases l with a|a|a
  · exact .inl a
  · rw [a,tt] at t
    change (p.E (step x i) p.k && _)=true at t
    simp [v] at t
  · exact .inr a

theorem tipU (p:Instance)(w:p.W=0)(c:p.cut x i):
    ∃y,p.cut y i ∧ slot y i=slot x i ∧ p.E (step y i) p.k=false:=by
  cases t:p.E (step x i) p.k
  · exact ⟨x,c,rfl,t⟩
  have q:=p.smallCross w c
  have u:p.E x p.k=false:=by cases u:p.E x p.k <;>simp_all [cross]
  exact ⟨_,p.reverse c,ends _ _,by rw [twice,u]⟩

theorem axisUU (p:Instance)(w:p.W=0)(c:p.cut x i)(v:p.E (step x i) p.k=false)
    (z:p.E x p.k=false)(u:p.paid x i e):e.1=i:=by
  obtain ⟨_,q,_⟩:=p.located w c v u
  have a:=p.zeroBuy w (p.buyPaid c u)
  rcases q.2.2.2.2.2 with f|f
  · rw [f,tt] at a
    change (p.E x p.k && _)=true at a
    simp [z] at a
  · rw [f];rfl

theorem crossOne (p:Instance)(w:p.W=0)(q:Q p.E=0)(c:p.cut x i):p.cross x i=1:=by
  have z:=p.smallCross w c
  by_cases h:p.cross x i=0
  case neg=>omega
  have u:p.E x p.k=false ∧ p.E (step x i) p.k=false:=by
    cases a:p.E x p.k <;>cases b:p.E (step x i) p.k <;>simp_all [cross]
  obtain ⟨y,j,cy,ny,_⟩:=p.third c c
  obtain ⟨z,d,e,uz⟩:=p.tipU w cy
  have ne:slot x i≠slot z j:=by rwa [e]
  have t:=p.demand q c
  have s:=p.demand q d
  have b:=p.smallCross w d
  have a:=p.limit
  obtain ⟨A,B,ab,a₁,a₂,b₁,b₂⟩:=p.couple c d (by omega)
  obtain ⟨a,h₁,h₂⟩:=p.located w c u.2 a₁
  obtain ⟨b,k₁,k₂⟩:=p.located w d uz a₂
  obtain ⟨f,l₁,l₂⟩:=p.located w c u.2 b₁
  obtain ⟨g,m₁,m₂⟩:=p.located w d uz b₂
  have af:a≠f:=by intro v;rw [v] at h₂;exact ab (h₂.trans l₂.symm)
  by_cases parallel:j=i
  · subst j
    have xz:x≠z:=by intro v;exact ne (by rw [v])
    have xp:x≠step z i:=by intro v;exact ne (by rw [v,ends])
    exact (Geometry76.parallel (List.mem_range.mp c.1) xz xp d.2.2.2 p.odd af h₁ k₁ l₁ m₁).elim
  have hA:=p.axisUU w c u.2 u.1 a₁
  have hB:=p.axisUU w c u.2 u.1 b₁
  have f (a:Key)(o:Axis)(ha:a.1=i)(t:Geometry76.pays p.r p.k z j o a):a=slot z i:=by
    rcases t.2.2.2.2.2 with u|u
    · rw [u] at ha;change o=i at ha;rw [u,ha]
    · rw [u] at ha;exact (parallel ha).elim
  exact (ab ((f _ _ hA k₁).trans (f _ _ hB m₁).symm)).elim

theorem keySide (x:Nat)(i k:Axis)(ik:i≠k):(slot x i).2.testBit k.val=x.testBit k.val:=by
  cases t:x.testBit i.val <;>simp [slot,t,Edge76.stay x i k ik]

theorem payerSide (p:Instance)(c:p.cut x i)(q:p.paid x i e):
    e.2.testBit p.k.val=x.testBit p.k.val:=by
  obtain ⟨b,u,v⟩:=q
  have f:=p.aimed x i b;rw [←v]at f
  rcases f with e|e|e
  · rw [e,keySide x _ _ u.2.1]
  · rw [e,keySide _ _ _ u.2.1,Edge76.stay _ _ _ c.2.1]
  · rw [e,keySide _ _ _ c.2.1,Edge76.stay _ _ _ u.2.1]

theorem sameSide (p:Instance)(w:p.W=0)(q:Q p.E=0)(c:p.cut x i)(d:p.cut y j):
    x.testBit p.k.val=y.testBit p.k.val:=by
  have z:=p.smallCross w c
  have t:=p.demand q c
  have s:=p.demand q d
  have b:=p.smallCross w d
  have a:=p.limit
  obtain ⟨_,u,v⟩:=p.common c d (by omega)
  exact (p.payerSide c u).symm.trans (p.payerSide d v)
end Payers77.Instance

end

-- phase77/five/Five77.lean
section

namespace Payers77.Instance
open Core75 Fold75 Degree75 Budget76 Edge76 Repair75 Sectors76
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400

theorem dropArm (p:Instance)(t:p.E x p.k=true)(u:p.E (step x i) p.k=false)
    (hit:p.overlap x i b)(ttP:TT p.r p.k (p.payer x i b)=true):p.F x b=false:=by
  have a:p.E (step x b) p.k=true:=by
    rcases p.aimed x i b with e|e|e <;>rw [e,tt] at ttP
    · exact (Bool.and_eq_true_iff.mp ttP).2
    · have z:p.E (step x i) p.k=true:=(Bool.and_eq_true_iff.mp ttP).1
      rw [u] at z;cases z
    · exact (Bool.and_eq_true_iff.mp ttP).1
  simp [F,fold,hit.2.1,hit.2.2.1,t,a]

theorem drop (p:Instance)(w:p.W=0)(c:p.cut x i)(t:p.E x p.k=true)(u:p.E (step x i) p.k=false):
    atV p.F x + p.arms x i ≤ 7:=by
  have v:p.F x i=false:=by simp [F,fold,t,u,c.2.1,c.2.2.2]
  have pt(b:Axis):(p.F x b).toNat+p.hit x i b+(if b=i then 1 else 0)≤1:=by
    by_cases j:b=i
    · subst b;simp [v,hit,overlap]
    by_cases h:p.overlap x i b
    · have r:=p.dropArm t u h (p.zeroBuy w (p.buys c h))
      simp [j,hit,h,r]
    · simpa [j,hit,h] using Bool.toNat_le (p.F x b)
  have e:=totalLe axes _ _ (fun b _=>pt b)
  simp only [add,const,axLen,pick axes Sites75.nodup,if_pos (Sites75.member _)] at e
  change atV p.F x+p.arms x i+1≤8*1 at e
  omega

theorem fiveLimit (p:Instance)(a:p.a=5):Q p.E=0 ∧ p.W=0 ∧ Q p.F=4:=by
  have v:=p.limit
  have n:4≤Q p.E+Q p.F:=(entire p.r p.k p.odd).2
  omega

theorem flatLimit (p:Instance)(q:Q p.E=0)(t:Q p.F≤4)(s:Bool):shoreQ p.F p.k s=2:=by
  have u(b:Bool):2≤shoreQ p.E p.k b+shoreQ p.F p.k b:=(bounds p.r p.k p.odd b false).2.2.2.2
  have h(L:Lab):shoreQ L p.k s+shoreQ L p.k (!s)=Q L:=splitShore _ _ _
  have l:=h p.E;have f:=h p.F;have d:=u s;have c:=u (!s)
  omega

theorem homeSide (p:Instance)(h:x∈V):x∈shore p.k (x.testBit p.k.val):=by
  exact List.mem_filter.mpr ⟨h,by simp⟩
theorem tip (p:Instance)(w:p.W=0)(q:Q p.E=0)(l:Q p.F≤4)
    (c:p.cut x i)(t:p.E x p.k=true)(u:p.E (step x i) p.k=false):
    p.nils x i=0 ∧ charge (atV p.F x)=1:=by
  have a:=p.flatLimit q l (x.testBit p.k.val)
  have h:=Sites75.one _ (List.filter_sublist.nodup List.nodup_range) x (p.homeSide c.1)
    (fun y=>charge (atV p.F y))
  change charge (atV p.F x)≤shoreQ p.F p.k (x.testBit p.k.val) at h
  have m:=p.demand q c
  have v:=p.smallCross w c
  have n:=p.drop w c t u
  have b:∀d:Fin 5, charge d.val≤2 → d.val=4 ∧ charge d.val=1:=by decide +kernel
  have z:atV p.F x=4 ∧ charge (atV p.F x)=1:=b ⟨atV p.F x,by omega⟩ (show charge (atV p.F x)≤2 by omega)
  omega

theorem unequal (p:Instance)(c:p.cut x i)(d:p.cut y j)(h:p.nils x i=0)
    (k:p.nils y j=0)(n:slot x i≠slot y j):x≠y:=by
  intro t;subst y
  have neq:i≠j:=fun z=>n (by rw [z])
  have v:=p.meetNils c d neq
  omega

theorem tripleBound (l:List Nat)(nd:l.Nodup)(x y z:Nat)(hx:x∈l)(hy:y∈l)(hz:z∈l)
    (xy:x≠y)(xz:x≠z)(yz:y≠z)(f:Nat→Nat):f x+f y+f z≤total l f:=by
  have h:=totalLe l (fun a=>(if a=x then f a else 0)+(if a=y then f a else 0)+
     (if a=z then f a else 0)) f
    (by intro a _;by_cases e:a=x <;>by_cases u:a=y <;>by_cases v:a=z <;>simp_all)
  simpa only [add,pick l nd,if_pos hx,if_pos hy,if_pos hz] using h

theorem flatImpossible (p:Instance)(w:p.W=0)(q:Q p.E=0)(l:Q p.F≤4):False:=by
  obtain ⟨x,i,y,j,c,d,ne⟩:=p.twoCuts
  obtain ⟨z,k,e,nx,ny⟩:=p.third c d
  obtain ⟨u,cu,zu,tu,f₁⟩:=p.orient c (p.crossOne w q c)
  obtain ⟨v,cv,zv,tv,f₂⟩:=p.orient d (p.crossOne w q d)
  obtain ⟨t,ct,zt,tt,f₃⟩:=p.orient e (p.crossOne w q e)
  obtain ⟨a,b⟩:=p.tip w q l cu tu f₁
  obtain ⟨r,s⟩:=p.tip w q l cv tv f₂
  obtain ⟨m,n⟩:=p.tip w q l ct tt f₃
  have uv:=p.unequal cu cv a r (by rwa [zu,zv])
  have ut:=p.unequal cu ct a m (by rwa [zu,zt])
  have vt:=p.unequal cv ct r m (by rwa [zv,zt])
  let f:=u.testBit p.k.val
  have hw:u∈shore p.k f:=p.homeSide cu.1
  have hv:v∈shore p.k f:=by unfold f;rw [p.sameSide w q cu cv];exact p.homeSide cv.1
  have ht:t∈shore p.k f:=by unfold f;rw [p.sameSide w q cu ct];exact p.homeSide ct.1
  have g:=tripleBound (shore p.k f) (List.filter_sublist.nodup List.nodup_range) u v t hw hv ht
    uv ut vt (fun x=>charge (atV p.F x))
  change charge (atV p.F u)+charge (atV p.F v)+charge (atV p.F t)≤shoreQ p.F p.k f at g
  have h:=p.flatLimit q l f
  omega

theorem fourAdds (p:Instance):p.a≤4:=by
  have h:=p.limit
  by_cases t:p.a=5
  · obtain ⟨q,w,v⟩:=p.fiveLimit t
    exact (p.flatImpossible w q (by omega)).elim
  · omega
end Payers77.Instance

namespace Five77
open Core75 Repair75 Bound75
theorem fourAdditions (g r:Graph)(sq:free g)(big:683≤edgeCount g)(k:Axis)
    (keep:agrees g r k)(odd:oddShores r k)(three:delta r g=3):delta g r≤4:=by
  let p:Payers77.Instance:=⟨g,r,k,sq,big,keep,odd,three⟩
  exact p.fourAdds
end Five77

end

-- phase77/five/Spread77.lean
section
namespace Spread77
open Core75 Degree75 Bound75 Repair75 Payers77
set_option maxHeartbeats 1000000

def rot (b : Nat) := b % 4
def sig (b : Fin 16) (i : Nat) := b.val.testBit (rot i)
def tally (s : Nat → Bool) := (s 0).toNat + (s 1).toNat + (s 2).toNat + (s 3).toNat
def removed (g r : Fin 16) (i : Nat) := sig g i && !sig r i
def flips (g r : Fin 16) := tally (fun i => sig g i ^^ sig r i)
def blockers (g r : Fin 16) := tally (fun i => removed g r i && sig r (i+1) && sig r (i+3))
def nils (g r : Fin 16) := tally (fun i => removed g r i && !sig r (i+1) && !sig r (i+3))
def meet (g r : Fin 16) := tally (fun i => removed g r i && removed g r (i+1))
def defect (g : Fin 16) := 1 - tally (sig g) % 2

theorem square : ∀g r : Fin 16, tally (sig g) ≤ 3 → defect r = 0 →
    defect g + 2*blockers g r + 2*meet g r ≤ flips g r + 2*nils g r := by
  decide +kernel

theorem vertex : ∀m d : Fin 9,
    5*m.val ≤ m.val*d.val + charge d.val + m.val*(m.val-1)/2 := by
  decide +kernel

-- B: blockers, N: nils, C: meetings, S: sum of repaired degrees with
-- removal incidence multiplicities, J: crossing incidences at removals.
structure Counts (r a w q h : Nat) where
  B : Nat
  N : Nat
  C : Nat
  S : Nat
  J : Nat
  squareSum : h + 2*B + 2*C ≤ 6*(r+a) + 2*N
  vertexSum : 10*r ≤ S + q + C
  edgeSum : S + N = 6*r + B + J
  crossings : J ≤ r+w

theorem horizontal {r a w q h : Nat} (v : Counts r a w q h) :
    h ≤ 6*a + 2*w + 2*q := by
  have b:=v.squareSum
  have c:=v.vertexSum
  have d:=v.edgeSum
  have e:=v.crossings
  omega

theorem small (p : Instance) (h : Nat) (v : Counts 3 p.a p.W (Q p.E) h) :
    h ≤ 28 ∧ 3+p.a ≤ 7 := by
  have a:=p.fourAdds
  have b:=p.limit
  have c:4≤Q p.E+Q p.F:=(Sectors76.entire p.r p.k p.odd).2
  have d:=horizontal v
  omega

theorem noThree (x y z : Instance) (D a b c I : Nat) (lower : 53 ≤ D)
    (hx : Counts 3 x.a x.W (Q x.E) a)
    (hy : Counts 3 y.a y.W (Q y.E) b)
    (hz : Counts 3 z.a z.W (Q z.E) c)
    (incidence : 2*D ≤ a+b+c+I)
    (internal : I ≤ (3+x.a)+(3+y.a)+(3+z.a)) : False := by
  have u:=small x a hx
  have v:=small y b hy
  have w:=small z c hz
  omega
end Spread77
end

-- phase77/five/Glue77.lean
section
namespace Glue77
open Payers77
set_option maxHeartbeats 1000000

-- Smallest total size of a cut for 0, 1, 2, 3 minority sites on disjoint Q6.
def profile (l : Nat) := if l=0 then 0 else if l=1 then 6 else if l=2 then 10 else if l=3 then 14 else 15
theorem sumProfile (a b : Nat) : profile (a+b) ≤ profile a + profile b := by
  by_cases sa:a≤3
  · by_cases sb:b≤3
    · have t:∀c d:Fin 4, profile (c.val+d.val) ≤ profile c.val + profile d.val:=by
        decide +kernel
      exact t ⟨a,by omega⟩ ⟨b,by omega⟩
    · have t:profile b=15:=by simp [profile, show b≠0 by omega,show b≠1 by omega,
        show b≠2 by omega,show b≠3 by omega]
      rw [t]
      have u:profile (a+b)=15:=by simp [profile, show a+b≠0 by omega,show a+b≠1 by omega,
        show a+b≠2 by omega,show a+b≠3 by omega]
      omega
  · have t:profile a=15:=by simp [profile, show a≠0 by omega,show a≠1 by omega,
      show a≠2 by omega,show a≠3 by omega]
    have u:profile (a+b)=15:=by simp [profile, show a+b≠0 by omega,show a+b≠1 by omega,
      show a+b≠2 by omega,show a+b≠3 by omega]
    omega

-- Full-odd repair via the same square and vertex sums in eight dimensions.
theorem full (r a D Q B C N S k g : Nat) (big : 683 ≤ g)
    (delta : k+r=g+a) (odd : Q+3*k=2048)
    (squareSum : D+2*B+2*C ≤ 7*(r+a)+2*N)
    (vertexSum : 10*r ≤ S+Q+C) (edgeSum : S+N=7*r+B) :
    D+2 ≤ 7*r+a := by omega

theorem noEven (x y : Instance) (l disc g ordinary dij : Nat)
    (big : 683 ≤ g) (shares : ordinary ≤ 4*133+3)
    (planar : g+dij ≤ ordinary+3*64)
    (cut : profile l ≤ disc) (cap : disc ≤ 6+x.a+y.a)
    (even : 64 ≤ dij+6+x.a+y.a+l) : False := by
  have a:=x.fourAdds
  have b:=y.fourAdds
  unfold profile at cut
  repeat' first | omega | split at cut

-- Drop the higher weighted cost on the six shared directions.
structure Weight (A l disc r a D : Nat) where
  commonR : Nat
  commonA : Nat
  dropped : Nat
  isop : profile l ≤ disc
  common : disc ≤ commonR + commonA
  rc : commonR ≤ 6
  ac : commonA ≤ A
  expensive : 7*commonR+commonA ≤ 2*dropped
  repair : 7*r+a+dropped ≤ 42 + A + 7*l
  bound : D+2 ≤ 7*r+a

theorem maximum (A l disc r a D : Nat) (p : Weight A l disc r a D) (small : A ≤ 8) :
    D ≤ 44+A := by
  obtain ⟨u,v,t,i,c,f,g,h,j,k⟩:=p
  unfold profile at i
  repeat' first | omega | split at i

theorem noPair (x y : Instance) (l disc r a D : Nat) (p : Weight (x.a+y.a) l disc r a D)
    (lo : 53 ≤ D) : False := by
  have u:=x.fourAdds
  have v:=y.fourAdds
  have w:=maximum _ _ _ _ _ _ p (by omega)
  omega

-- Alternatively drop the higher number of edits on the shared directions.
theorem noPairDistance (x y : Instance) (l disc r a dropped : Nat)
    (cut : profile l ≤ disc) (cap : disc ≤ 6+x.a+y.a)
    (large : disc ≤ 2*dropped)
    (stitch : r+a+dropped ≤ 6+x.a+y.a+l)
    (removed : r ≤ 6+l) (odd : a+1 ≤ r) (distance : 13 ≤ r+a) : False := by
  have u:=x.fourAdds
  have v:=y.fourAdds
  unfold profile at cut
  repeat' first | omega | split at cut
end Glue77
end

-- phase78/glue/Shared78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
def common (i j : Axis) := axes.filter fun a => a≠i ∧ a≠j
def part (L : List Axis) (E : Lab) :=
  total L (fun a => total (Edge76.lower a) (fun x => (E x a).toNat))
def diff (g h : Graph) : Lab := fun x a => on g x a ^^ on h x a
def slope (f : Nat → Bool) : Lab := fun x a => f x ^^ f (step x a)
def volume (f : Nat → Bool) := total V (fun x => (f x).toNat)
def potential (i j : Axis) (E : Lab) (f : Nat → Bool) :=
  ∀ x∈V, ∀a∈common i j, E x a = slope f x a
def allOdd (h : Graph) := ∀x∈V, ∀a b : Axis, a≠b → even (shape (on h) a b x)=false
def distance (g h : Graph) := delta g h + delta h g
def Shrink := ∀ (i j : Axis), i≠j → ∀ f : Nat → Bool,
  part (common i j) (slope f) ≤ 14 →
  ∃ t, potential i j (slope f) t ∧ Glue77.profile (volume t) ≤ part (common i j) (slope f)
def NoEven := ∀ (g r h : Graph) (i j : Axis), i≠j → free g → 683≤edgeCount g →
  oddShores r i → delta r g=3 → distance g h ≤ 17 →
  (∀x∈V, even (shape (on h) i j x)=true) → False
def FullLimit := ∀h:Graph, allOdd h → edgeCount h≤682
end Shared78
end

-- phase78/glue/Integrate78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxHeartbeats 900000

@[simp] theorem memCommon (i j a : Axis) : a∈common i j ↔ a≠i ∧ a≠j := by
  simp [common,Sites75.member]

def extend (E : Lab) (f : Nat → Bool) (a : Axis) (x : Nat) :=
  if x.testBit a.val then f (step x a) ^^ E x a else f x

theorem along (E : Lab) (st : steady E) (f : Nat → Bool) (a : Axis) (x : Nat) :
    E x a = slope (extend E f a) x a := by
  simp only [slope,extend,Edge76.bit,twice,st x a]
  cases x.testBit a.val <;> cases f x <;> cases f (step x a) <;> cases E x a <;> rfl

theorem across (E : Lab) (f : Nat → Bool) (a b : Axis) (x : Nat) (ne:a≠b)
    (flat:even (shape E a b x)=true)
    (base:E x b=slope f x b) (up:E (step x a) b=slope f (step x a) b) :
    E x b=slope (extend E f a) x b := by
  have h:∀n m u v w z : Bool,
    even (u,v,w,z)=true → z=(n ^^ m) → w=((n ^^ u) ^^ (m ^^ v)):=by decide +kernel
  simp only [slope,extend,Edge76.stay x b a (Ne.symm ne),commute x b a]
  cases x.testBit a.val
  · exact base
  · exact h _ _ _ _ _ _ flat up

def closed (E : Lab) (L : List Axis) :=
  ∀x∈V, ∀a∈L, ∀b∈L, a≠b → even (shape E a b x)=true

theorem integrate (E : Lab) (st:steady E) (L:List Axis) (f:closed E L) :
    ∃t,∀x∈V,∀a∈L,E x a=slope t x a:=by
  induction L with
  | nil=>exact ⟨fun _ => false, by simp⟩
  | cons a L ih=>
    obtain ⟨t,h⟩:=ih (by
      intro x hx c hc b hb cb
      exact f x hx c (by simp [hc]) b (by simp [hb]) cb)
    refine ⟨extend E t a,?_⟩
    intro x hx b hb
    by_cases eq:a=b
    · subst b; exact along E st t a x
    have v:b∈L:=by simpa [Ne.symm eq] using hb
    exact across E t a b x eq (f x hx a (by simp) b hb eq)
      (h x hx b v) (h _ (small x a hx) b v)

theorem discrepancy (r s:Graph) (i j:Axis) (u:oddShores r i) (v:oddShores s j) :
    ∃t,potential i j (diff r s) t:=by
  apply integrate
  · intro x a; simp [diff,same]
  intro x hx a ha b hb ne
  simp only [memCommon] at ha hb
  have t:∀a b c d w x y z:Bool,even (a,b,c,d)=false → even (w,x,y,z)=false →
      even (a ^^ w,b ^^ x,c ^^ y,d ^^ z)=true:=by decide +kernel
  exact t _ _ _ _ _ _ _ _ (u x (List.mem_range.mp hx) a b ne ha.1 hb.1) (v x (List.mem_range.mp hx) a b ne ha.2 hb.2)
end Shared78
end

-- phase78/glue/Uniform78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxRecDepth 6800
set_option maxHeartbeats 1300000

theorem sym (h:Graph)(a b:Axis)(x:Nat):
    even (shape (on h) a b x)=even (shape (on h) b a x):=by
  have w:∀p q r s:Bool,even (p,q,r,s)=even (r,s,p,q):=by decide +kernel
  exact w _ _ _ _
theorem alongPlane (h:Graph)(a b:Axis)(x:Nat):
    even (shape (on h) a b (step x a))=even (shape (on h) a b x):=by
  have w:∀p q r s:Bool,even (p,q,r,s)=even (p,q,s,r):=by decide +kernel
  simp only [shape,same,twice,commute x a b]
  exact w _ _ _ _

theorem sides (h:Graph)(i j:Axis)(ne:i≠j)(u:oddShores h i)(v:oddShores h j)
    (x:Nat)(hx:x∈V)(k:Axis):
    even (shape (on h) i j (step x k))=even (shape (on h) i j x):=by
  by_cases a:k=i
  · subst k;exact alongPlane _ _ _ _
  by_cases b:k=j
  · subst k;rw [sym,alongPlane,sym]
  have t:∀p q r s:Bool,even (p,q,r,s)=false → q= (!(p ^^ r ^^ s)):=by decide +kernel
  have s (z:Nat)(hz:z∈V)(l m:Axis)(lk:l≠k)(lm:l≠m)(km:k≠m)(o:oddShores h m):
      on h (step z k) l= (!(on h z l ^^ on h z k ^^ on h (step z l) k)) :=
    t _ _ _ _ (o _ (List.mem_range.mp hz) _ _ lk lm km)
  have c(z:Nat)(hz:z∈V):=s z hz i j (Ne.symm a) ne b v
  have d(z:Nat)(hz:z∈V):=s z hz j i (Ne.symm b) (Ne.symm ne) a u
  simp only [shape, commute x k j,commute x k i,c x hx,c _ (small x j hx),
    d x hx,d _ (small x i hx),commute x j i]
  have w:∀p q r s a b c d:Bool,
    even (!(p ^^ a ^^ b),!(q ^^ c ^^ d),!(r ^^ a ^^ c),!(s ^^ b ^^ d))=
    even (p,q,r,s):=by decide +kernel
  exact w _ _ _ _ _ _ _ _

theorem descent : ∀x:Fin 256, x.val=0 ∨ ∃i:Axis,step x.val i<x.val:=by
  have p:∀x:Fin 256,x.val=0 ∨ axes.any (fun i=>step x.val i<x.val)=true:=by decide +kernel
  intro x
  rcases p x with z|d
  · exact .inl z
  obtain ⟨i,_,h⟩:= List.any_eq_true.mp d
  exact .inr ⟨i,of_decide_eq_true h⟩

theorem constantOn (f:Nat→Bool)(st:∀x∈V,∀i:Axis,f (step x i)=f x)
    (x:Nat)(hx:x∈V):f x=f 0:=by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    rcases descent ⟨n,List.mem_range.mp hx⟩ with e|⟨i,v⟩
    · change n=0 at e;subst n;rfl
    · exact (st _ hx i).symm.trans (ih _ v (small _ i hx))

theorem uniform (h:Graph)(i j:Axis)(ij:i≠j)(u:oddShores h i)(v:oddShores h j):
    allOdd h ∨ (∀x∈V,even (shape (on h) i j x)=true):=by
  have t:=constantOn (fun x=>even (shape (on h) i j x)) (sides h i j ij u v)
  cases w:even (shape (on h) i j 0)
  · left;intro x hx a b ab
    have l:=List.mem_range.mp hx
    have z:= (t x hx).trans w
    by_cases e:a=i
    · subst a
      by_cases f:b=j
      · subst b;exact z
      · exact v x l i b ab ij f
    by_cases f:b=i
    · subst b
      by_cases g:a=j
      · subst a;rw [sym];exact z
      · exact v x l a i ab g ij
    exact u x l a b ab e f
  · exact .inr (fun x hx=>(t x hx).trans w)
end Shared78
end

-- phase78/glue/Stitch78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxRecDepth 5600
set_option maxHeartbeats 1000000

def joined (r s : Graph)(j : Axis)(f : Nat → Bool) : Lab := fun x a =>
  if a=j then on r x a ^^ slope f x a else on s x a
def stitch (r s : Graph)(j : Axis)(f : Nat → Bool) : Graph :=fun n=>
  joined r s j f (n/8) ⟨n%8,by omega⟩

theorem steadyJoin (r s:Graph)(j:Axis)(f:Nat → Bool) :steady (joined r s j f):=by
  intro x a
  simp only [joined,same,slope,twice,Bool.xor_comm]
theorem stitched (r s:Graph)(j:Axis)(f:Nat → Bool)(x:Nat)(i:Axis) :
    on (stitch r s j f) x i=joined r s j f x i:=by
  have hi:=i.isLt
  have t:addr x i / 8=min x (step x i):=by unfold addr;omega
  have u:(⟨addr x i %8,by omega⟩:Axis)=i:=by apply Fin.ext;unfold addr;dsimp;omega
  change joined r s j f (addr x i /8) ⟨addr x i%8,_⟩=_
  rw [t,u]
  by_cases p:x≤step x i
  · rw [Nat.min_eq_left p]
  · rw [Nat.min_eq_right (by omega)];exact steadyJoin _ _ _ _ _ _

theorem joinedR (r s:Graph)(i j:Axis)(f:Nat → Bool)(z:potential i j (diff r s) f)
    (x:Nat)(hx:x∈V)(a:Axis)(ai:a≠i):
    on (stitch r s j f) x a=(on r x a ^^ slope f x a):=by
  rw [stitched,joined]
  by_cases aj:a=j
  · rw [if_pos aj]
  · rw [if_neg aj,←z x hx a (memCommon i j a|>.mpr ⟨ai,aj⟩)]
    unfold diff
    cases on r x a <;>cases on s x a <;>rfl

theorem shores (r s:Graph)(i j:Axis)(f:Nat → Bool)(z:potential i j (diff r s) f)
    (u:oddShores r i)(v:oddShores s j):
    oddShores (stitch r s j f) i ∧ oddShores (stitch r s j f) j:=by
  constructor
  · intro x h a b ne ai bi
    have hx:x∈V:=List.mem_range.mpr h
    have q:=joinedR r s i j f z
    have p:∀a b c d x y u v:Bool,
      even (a ^^ (x ^^ y),b ^^ (u ^^ v),c ^^ (x ^^ u),d ^^ (y ^^ v))=
      even (a,b,c,d):=by decide +kernel
    simp only [shape,q x hx a ai,q _ (small x b hx) a ai,q x hx b bi,
      q _ (small x a hx) b bi,slope,commute x b a,p]
    exact u x h a b ne ai bi
  · intro x h a b ne aj bj
    simp only [shape,stitched,joined,if_neg aj,if_neg bj]
    exact v x h a b ne aj bj
end Shared78
end

-- phase78/glue/Loss78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxHeartbeats 900000

theorem commC (i j:Axis):common i j=common j i:=by simp [common,and_comm]
theorem eqC (i j:Axis)(E F:Lab)(p:∀x∈V,∀a∈common i j,E x a=F x a):
    part (common i j) E=part (common i j) F:=by
  apply totalCong;intro a ha;apply totalCong;intro x hx;rw [p x (List.mem_filter.mp hx).1 a ha]
theorem leAll (i j:Axis)(E:Lab): part (common i j) E≤part axes E:=by
  unfold part common;rw [filtered];apply totalLe;intro a _
  split <;>omega
theorem distEq (g h:Graph):part axes (diff g h)=distance g h:=by
  unfold part diff distance delta edgeCount
  rw [←add];apply totalCong;intro a _
  rw [←add];apply totalCong;intro x _
  change (_ ^^ _).toNat=(on h x a && !on g x a).toNat+(on g x a && !on h x a).toNat
  cases on g x a <;>cases on h x a <;>rfl

theorem triangle (r s g:Graph)(L:List Axis):
    part L (diff r s) ≤ part L (diff g r)+part L (diff g s):=by
  unfold part diff
  rw [←add];apply totalLe;intro a _
  rw [←add];apply totalLe;intro x _
  cases on r x a <;>cases on s x a <;>cases on g x a <;>decide

theorem slopeLe (f:Nat→Bool)(j:Axis):
    total (Edge76.lower j) (fun x=>(slope f x j).toNat) ≤ volume f:=by
  let p:=fun x:Nat=>if !x.testBit j.val then (slope f x j).toNat else 0
  unfold Edge76.lower;rw [filtered];change total V p≤volume f
  have h(x:Nat):p x+p (step x j)≤(f x).toNat+(f (step x j)).toNat:=by
    simp only [p,Edge76.bit,slope,twice]
    cases x.testBit j.val <;>cases f x <;>cases f (step x j) <;>decide
  have t:=totalLe V _ _ (fun x _=>h x)
  rw [add,add,repeatSum p j,repeatSum (fun x=>(f x).toNat) j] at t
  unfold volume;omega

def cmp (m:Bool→Bool→Bool)(g h:Graph):Lab:=fun x a=>m (on g x a) (on h x a)
theorem loss (m:Bool→Bool→Bool)(g r s:Graph)(i j:Axis)(f:Nat→Bool):
    part axes (cmp m g (stitch r s j f))+part (common i j) (cmp m g r) ≤
    part axes (cmp m g r)+part axes (cmp m g s)+volume f:=by
  let w:=fun p:Graph=>fun a:Axis=>total (Edge76.lower a) (fun x=>(cmp m g p x a).toNat)
  have one (a:Axis)(ne:a≠j):w (stitch r s j f) a=w s a:=by
    unfold w cmp;simp only [stitched,joined,if_neg ne]
  have two:w (stitch r s j f) j≤w r j+volume f:=by
    have point(x:Nat):(cmp m g (stitch r s j f) x j).toNat ≤
        (cmp m g r x j).toNat + (slope f x j).toNat:=by
      simp only [cmp,stitched,joined,↓reduceIte]
      cases slope f x j
      · simp
      · have t:=Bool.toNat_le (m (on g x j) (on r x j ^^ true))
        simp only [Bool.toNat_true];omega
    have t:=totalLe (Edge76.lower j) _ _ (fun x _=>point x)
    rw [add] at t
    have a:=slopeLe f j
    unfold w;omega
  have point(a:Axis):w (stitch r s j f) a+(if decide (a≠i ∧ a≠j) then w r a else 0)
      ≤ w r a+w s a+(if a=j then volume f else 0):=by
    by_cases eq:a=j
    · subst a;simp;omega
    · rw [one a eq];split <;>omega
  have t:=totalLe axes _ _ (fun a _=>point a)
  simp only [add,pick axes Sites75.nodup,if_pos (Sites75.member j)] at t
  unfold part common;rw [filtered];exact t

theorem cost (g r s:Graph)(i j:Axis)(f:Nat→Bool):
    distance g (stitch r s j f)+part (common i j) (diff g r) ≤ distance g r+distance g s+volume f := by
  have w:=loss Bool.xor g r s i j f
  change part axes (diff g _)+part (common i j) (diff g r)≤part axes (diff g r)+part axes (diff g s)+_ at w
  simpa only [distEq] using w

theorem outCost (g r s:Graph)(i j:Axis)(f:Nat→Bool):
    delta (stitch r s j f) g ≤ delta r g+delta s g+volume f := by
  have w:=loss (fun a b=>a && !b) g r s i j f
  change delta (stitch r s j f) g + _ ≤ delta r g+delta s g+volume f at w
  omega
end Shared78
end

-- phase78/glue/Distance78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxRecDepth 5800
set_option maxHeartbeats 1100000

def Repair3 (g r:Graph)(i:Axis):=agrees g r i ∧ oddShores r i ∧ delta r g=3

theorem oriented (cut:Shrink)(evenOff:NoEven)(oddLimit:FullLimit)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:Repair3 g r i)(v:Repair3 g s j)
    (ord:part (common i j) (diff g s) ≤ part (common i j) (diff g r)):
    ∃h,allOdd h ∧ distance g h≤12:=by
  have d₁:distance g r≤7:=by
    have t:=Five77.fourAdditions _ _ sq big i u.1 u.2.1 u.2.2
    unfold distance;rw [u.2.2];omega
  have d₂:distance g s≤7:=by
    have t:=Five77.fourAdditions _ _ sq big j v.1 v.2.1 v.2.2
    unfold distance;rw [v.2.2];omega
  let disc:=part (common i j) (diff r s)
  let dropped:=part (common i j) (diff g r)
  have t:=triangle r s g (common i j)
  have v₁:=leAll i j (diff g r)
  rw [distEq] at v₁
  have v₂:=leAll i j (diff g s)
  rw [distEq] at v₂
  have cap:disc≤14:=by unfold disc;omega
  have bigDrop:disc≤2*dropped:=by unfold dropped disc;omega
  obtain ⟨w,hw⟩:=discrepancy _ _ _ _ u.2.1 v.2.1
  have c:disc=part (common i j) (slope w):=eqC _ _ _ _ hw
  obtain ⟨f,hf,smallCut⟩:=cut i j ne w (c ▸ cap)
  rw [←c] at smallCut
  have pot:potential i j (diff r s) f:=fun x hx a ha=>(hw _ hx _ ha).trans (hf _ hx _ ha)
  let h:=stitch r s j f
  have b:=cost g r s i j f
  change distance g h+dropped≤_ at b
  have sh:=shores r s i j f pot u.2.1 v.2.1
  have little:volume f=0 ∨ volume f+2≤dropped:=by
    unfold Glue77.profile at smallCut
    repeat' first | omega | split at smallCut
  have D:distance g h≤14:=by omega
  have hO:allOdd h:=by
    rcases uniform h i j ne sh.1 sh.2 with yes|no
    · exact yes
    · exact (evenOff g r h i j ne sq big u.2.1 u.2.2 (by omega) no).elim
  refine ⟨h,hO,?_⟩
  rcases little with zero|pos
  · have R:=outCost g r s i j f
    change delta h g≤_ at R
    rw [u.2.2,v.2.2,zero] at R
    have lim:=oddLimit _ hO
    have e:=difference g h
    unfold distance;omega
  · omega

theorem glued (cut:Shrink)(evenOff:NoEven)(oddLimit:FullLimit)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:Repair3 g r i)(v:Repair3 g s j):
    ∃h,allOdd h ∧ distance g h≤12:=by
  by_cases t:part (common i j) (diff g s)≤part (common i j) (diff g r)
  · exact oriented cut evenOff oddLimit g r s sq big i j ne u v t
  · apply oriented cut evenOff oddLimit g s r sq big j i (Ne.symm ne) v u
    rw [commC];omega

theorem uniqueAxis (cut:Shrink)(evenOff:NoEven)(oddLimit:FullLimit)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (prior:∀h,allOdd h → 13≤distance g h)
    (i j:Axis)(u:Repair3 g r i)(v:Repair3 g s j):i=j:=by
  by_cases ne:i=j
  · exact ne
  obtain ⟨h,ho,d⟩:=glued cut evenOff oddLimit g r s sq big i j ne u v
  have t:=prior _ ho
  omega
end Shared78
end

-- phase78/glue/PairBase78.lean
section
namespace PairBase78
open Shared78 Core75 Fold75 Bound75 Repair75

def ShrinkN (n:Nat) := ∀ (i j : Axis), i≠j → ∀ f : Nat → Bool,
  part (common i j) (slope f) ≤ n →
  ∃ t, potential i j (slope f) t ∧
    (volume t=0 ∨ 2*volume t+4 ≤ part (common i j) (slope f))

def NoEvenN (n:Nat) := ∀ (g h : Graph) (i j : Axis), i≠j → free g → 683≤edgeCount g →
  oddShores h i → distance g h ≤ n →
  (∀x∈V, even (shape (on h) i j x)=true) → False

abbrev Shrink16 := ShrinkN 16
abbrev NoEven16 := NoEvenN 16

def col (g : Graph) (a:Axis) := total (Edge76.lower a) (fun x=>(on g x a).toNat)
def polarity (g:Graph) (i j:Axis) (v:Nat) :=
  total (common i j) (fun a=> if col g a%2=v then 1 else 0)
def minority (g:Graph)(i j:Axis) := min (polarity g i j 0) (polarity g i j 1)
end PairBase78
end

-- phase78/glue/Parity78.lean
section
namespace PairBase78
open Core75 Fold75 Degree75 Repair75 Bound75 Shared78
set_option maxHeartbeats 800000
def half (f:Nat→Nat)(i:Axis)(x:Nat):=if !x.testBit i.val then f x else 0
theorem double (f:Nat→Nat)(i:Axis)(h:∀x,f (step x i)=f x):
    total V f=2*total V (half f i):=by
  have key(x:Nat):f x=half f i x+half f i (step x i):=by
    simp only [half,Edge76.bit,h]
    cases x.testBit i.val <;>simp
  have w:=totalCong V _ _ (fun x _=>key x)
  rw [add,repeatSum (half f i) i]at w
  omega
theorem four (f:Nat→Nat)(i j:Axis)(ne:i≠j)(a:∀x,f (step x i)=f x)
    (b:∀x,f (step x j)=f x):∃w,total V f=4*w:=by
  have u:=double f i a
  have v:=double (half f i) j (by intro x;simp [half,Edge76.stay x j i (Ne.symm ne),b])
  exact ⟨total V (half (half f i) j), by omega⟩
theorem dc (g:Graph)(i:Axis):dir (on g) i=2*col g i:=by
  unfold dir col Edge76.lower;rw [filtered]
  exact double (fun x=>(on g x i).toNat) i (fun x=>by simp [same])
def m (g:Graph)(i j:Axis)(x:Nat):=(on g x i).toNat+(on g (step x j) i).toNat+
  (on g x j).toNat+(on g (step x i) j).toNat
theorem commonParity (g:Graph)(i j:Axis)(ne:i≠j)
    (odd:∀x∈V,even (shape (on g) i j x)=false): col g i%2=col g j%2:=by
  let f:=fun x => m g i j x / 2
  have a(x:Nat):f (step x i)=f x:=by
    simp only [f,m,commute x i j,twice,same]
    omega
  have b(x:Nat):f (step x j)=f x:=by
    simp only [f,m,commute x j i,twice,same]
    omega
  obtain ⟨w,size⟩:=four f i j ne a b
  have key:∀a b c d:Bool,even (a,b,c,d)=false →
      let y:=a.toNat+b.toNat+c.toNat+d.toNat; y=1+2*(y/2):=by decide +kernel
  have p(x:Nat)(hx:x∈V):m g i j x=1+2*f x:=key _ _ _ _ (odd _ hx)
  have u:=totalCong V _ _ p
  rw [add,const,vLen,scale,size] at u
  unfold m at u
  simp only [add] at u
  rw [repeatSum (fun x=>(on g x i).toNat) j,repeatSum (fun x=>(on g x j).toNat) i] at u
  change dir (on g) i+dir (on g) i+dir (on g) j+dir (on g) j=_ at u
  rw [dc,dc] at u;omega

theorem oddSame (g:Graph)(k:Axis)(ho:oddShores g k)(i j:Axis)(ik:i≠k)(jk:j≠k):
    col g i%2=col g j%2:=by
  by_cases ne:i=j
  · rw [ne]
  exact commonParity g i j ne (fun x hx=>ho x (List.mem_range.mp hx) i j ne ik jk)

theorem equalCol (g h:Graph)(i:Axis)
    (e:total (Edge76.lower i) (fun x=>(diff g h x i).toNat)=0):col g i=col h i:=by
  have key:∀a b:Bool,a.toNat≤b.toNat+(a ^^ b).toNat ∧ b.toNat≤a.toNat+(a ^^ b).toNat:=by decide +kernel
  have u:=totalLe (Edge76.lower i) _ _ (fun x _=>(key (on g x i) (on h x i)).1)
  have v:=totalLe (Edge76.lower i) _ _ (fun x _=>(key (on g x i) (on h x i)).2)
  unfold diff at e
  rw [add,e] at u v
  unfold col;omega

theorem necessary (g h:Graph)(i j:Axis)(ne:i≠j)(ho:oddShores h i):
    minority g i j≤part (common i j) (diff g h):=by
  let v:=1-(col h j%2)
  have ult:v≤1:=by unfold v;omega
  have hlow:minority g i j≤polarity g i j v:=by
    unfold minority
    by_cases t:v=0
    · rw [t];omega
    · rw [show v=1 by omega];omega
  apply Nat.le_trans hlow
  unfold polarity part
  apply totalLe;intro a ha
  have sym:=oddSame h i ho a j ((memCommon _ _ _).mp ha).1 (Ne.symm ne)
  split
  · by_cases z:total (Edge76.lower a) (fun x=>(diff g h x a).toNat)=0
    · have e:=equalCol g h a z;unfold v at *;omega
    · omega
  · exact Nat.zero_le _
end PairBase78
end

-- phase78/glue/Pair78.lean
section
namespace PairBase78
open Shared78 Core75 Fold75 Repair75 Bound75
set_option maxHeartbeats 900000
theorem ordered (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (upper:distance g r+distance g s≤n)
    (ord:part (common i j) (diff g s) ≤ part (common i j) (diff g r)):
    ∃h,allOdd h ∧ distance g h+min 2 (part (common i j) (diff g r))≤distance g r+distance g s:=by
  let disc:=part (common i j) (diff r s)
  let dropped:=part (common i j) (diff g r)
  have t:=triangle r s g (common i j)
  have v₁:=leAll i j (diff g r)
  rw [distEq] at v₁
  have v₂:=leAll i j (diff g s)
  rw [distEq] at v₂
  have cap:disc≤n:=by unfold disc;omega
  have bigDrop:disc≤2*dropped:=by unfold dropped disc;omega
  obtain ⟨w,hw⟩:=discrepancy _ _ _ _ u v
  have c:disc=part (common i j) (slope w):=eqC _ _ _ _ hw
  obtain ⟨f,hf,smallCut⟩:=cut i j ne w (c ▸ cap)
  rw [←c] at smallCut
  have pot:potential i j (diff r s) f:=fun x hx a ha=>(hw _ hx _ ha).trans (hf _ hx _ ha)
  let h:=stitch r s j f
  have b:=cost g r s i j f
  change distance g h+dropped≤_ at b
  have sh:=shores r s i j f pot u v
  have D:distance g h+min 2 dropped≤distance g r+distance g s:=by omega
  rcases uniform h i j ne sh.1 sh.2 with yes|no
  · exact ⟨h,yes,D⟩
  · exact (evenOff g h i j ne sq big sh.1 (by omega) no).elim

def more (g r s:Graph)(i j:Axis):=
  max (part (common i j) (diff g r)) (part (common i j) (diff g s))
theorem paired (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (upper:distance g r+distance g s≤n):
    ∃h,allOdd h ∧ distance g h+min 2 (more g r s i j)≤distance g r+distance g s:=by
  unfold more
  by_cases t:part (common i j) (diff g s)≤part (common i j) (diff g r)
  · rw [Nat.max_eq_left t]
    exact ordered n cut evenOff g r s sq big i j ne u v upper t
  · have z:part (common j i) (diff g r)≤part (common j i) (diff g s):=by rw [commC];omega
    obtain ⟨h,a,b⟩:=ordered n cut evenOff g s r sq big j i (Ne.symm ne) v u (by omega) z
    rw [commC] at b
    exact ⟨h,a,by omega⟩

theorem pair (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)(tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j):
    min (n+1) (tau+min 2 (minority g i j)) ≤ distance g r+distance g s:=by
  by_cases cap:distance g r+distance g s≤n
  · obtain ⟨h,ho,t⟩:=paired n cut evenOff g r s sq big i j ne u v cap
    have lower:=prior _ ho
    have p:=necessary g r i j ne u
    unfold more at t
    omega
  · omega

theorem equality (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)(tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (eq:distance g r+distance g s=tau)(bound:tau≤n):
    part (common i j) (diff g r)=0 ∧ part (common i j) (diff g s)=0 ∧
      ∃h,allOdd h ∧ distance g h=tau:=by
  obtain ⟨h,a,b⟩:=paired n cut evenOff g r s sq big i j ne u v (by omega)
  have p:=prior _ a
  unfold more at b
  exact ⟨by omega, by omega, h,a,by omega⟩

end PairBase78
end

-- phase78/glue/Profile78.lean
section
namespace PairBase78
open Core75 Shared78 Fold75 Bound75
set_option maxHeartbeats 850000
theorem length (i j:Axis)(ne:i≠j):(common i j).length=6:=by
  have h:∀i j:Axis,i≠j → (common i j).length=6:=by decide +kernel
  exact h i j ne

theorem paritySplit (g:Graph)(i j:Axis)(ne:i≠j):
    polarity g i j 0+polarity g i j 1=6:=by
  unfold polarity;rw [←add]
  have t(a:Axis):(if col g a%2=0 then 1 else 0)+(if col g a%2=1 then 1 else 0)=1:=by
    split <;>split <;>omega
  rw [totalCong _ _ _ (fun a _=>t a),const,length _ _ ne]

def isA (g:Graph)(k:Axis):=col g k=88 ∧ ∀a,a≠k→col g a=85

theorem aLight (g:Graph)(k i j:Axis)(A:isA g k)(ne:i≠j)(ik:i≠k)(jk:j≠k):
    minority g i j=1:=by
  have v(a:Axis):(if col g a%2=0 then 1 else 0)=(if a=k then 1 else 0):=by
    by_cases h:a=k
    · subst a;simp [A.1]
    · simp [h,A.2 a h]
  have p:polarity g i j 0=1:=by
    unfold polarity
    rw [totalCong _ _ _ (fun a _=>v a),pick (common i j) (List.filter_sublist.nodup Sites75.nodup) k (fun _=>1)]
    rw [if_pos ((memCommon _ _ _).mpr ⟨Ne.symm ik,Ne.symm jk⟩)]
  have t:=paritySplit g i j ne
  unfold minority;omega

theorem light (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)(lower:15≤n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)(prior:∀h,allOdd h → 15≤distance g h)
    (k i j:Axis)(A:isA g k)(ne:i≠j)(ik:i≠k)(jk:j≠k)(u:oddShores r i)(v:oddShores s j):
    16 ≤ distance g r+distance g s:=by
  have h:=pair n cut evenOff g r s sq big 15 prior i j ne u v
  rw [aLight g k i j A ne ik jk] at h
  omega
end PairBase78
end

-- phase78/Common78.lean
section
namespace Common78
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
theorem full :FullLimit:=by
  intro h o
  have sq:free h:=by
    intro x hx a b ab p
    have f:=o x (List.mem_range.mpr hx) a b ab
    simp [even,shape,p.1,p.2.1,p.2.2.1,p.2.2.2] at f
  exact twoOdd h sq 0 (fun x v a b t _ _=>o x (List.mem_range.mpr v) a b t)
theorem size (i j:Axis)(ne:i≠j):(common i j).length=6:=by
  have q:∀a b:Axis,a≠b→(common a b).length=6:=by decide +kernel
  exact q i j ne
theorem split (i j:Axis)(ne:i≠j)(f:Axis→Nat):
    total (common i j) f+f i+f j=total axes f:=by
  have m:=totalCong axes _ _ (fun a _=>show
    (if decide (a≠i ∧ a≠j) then f a else 0)+(if a=i then f a else 0)+(if a=j then f a else 0)=f a by
    by_cases x:a=i <;>by_cases y:a=j <;> simp [x,y,ne,Ne.symm ne])
  unfold common;rw [filtered]
  simp only [add,pick axes Sites75.nodup,if_pos (Sites75.member _)] at m
  exact m
theorem vertex (L:List Axis)(hn:L.length=6)(f:Axis→Bool):
    6*total L (fun a=>(f a).toNat)≤4+total L (fun a=>total L (fun b=>equal (f a) (f b))):=by
  let u:=total L (fun a=>(f a).toNat)
  let n:=total L (fun a=>(!f a).toNat)
  have w:u+n=6:=by
    unfold u n;rw [←add]
    have a(x:Axis):(f x).toNat+(!f x).toNat=1:=by cases f x <;>rfl
    simp [a,const,hn]
  have t (a:Axis):total L (fun b=>equal (f a) (f b))=u*(f a).toNat+n*(!f a).toNat:=by
    cases e:f a
    · simp [n,equal]
    · simp [u,equal]
  simp only [t,add,scale]
  change 6*u≤4+(u*u+n*n)
  have b:∀x:Fin 7,6*x.val≤4+(x.val*x.val+(6-x.val)*(6-x.val)):=by decide +kernel
  rw [show n=6-u by omega]
  exact b ⟨u,by omega⟩
theorem oddPair (g:Graph)(a b:Axis)(o:∀x∈V,even (shape (on g) a b x)=false):
    eqs (on g) a b=128:=by
  have w:∀u v s t:Bool,even (u,v,s,t)=false→corners equal (u,v,s,t)=2:=by decide +kernel
  have d:=around (on g) (same g) a b equal
  have m:census (on g) a b (corners equal)=512:=by
    unfold census
    have p(x:Nat)(v:x∈V):corners equal (shape (on g) a b x)=2:=w _ _ _ _ (o x v)
    rw [totalCong _ _ _ p,const,vLen]
  change _=4*eqs (on g) a b at d
  omega
theorem commonCost (g:Graph)(i j:Axis)(ne:i≠j)(odd:oddShores g i):
    total (common i j) (dir (on g))≤1066:=by
  let L:=common i j
  have z:L.length=6:=size i j ne
  have mem(a:Axis)(q:a∈L):a≠i:=by
    have b:decide (a≠i∧a≠j)=true:=(List.mem_filter.mp q).2
    exact (of_decide_eq_true b).1
  have b(a:Axis)(u:a∈L):total L (eqs (on g) a)=896:=by
    have c(d:Axis)(v:d∈L):eqs (on g) a d=128+(if d=a then 128 else 0):=by
      by_cases t:d=a
      · subst d;simp [eqs,equal,const,vLen]
      rw [if_neg t,Nat.add_zero]
      exact oddPair g a d (fun x hx=>odd x (List.mem_range.mp hx) a d (Ne.symm t) (mem a u) (mem d v))
    have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
    rw [totalCong _ _ _ c, add,const,z,pick L nd a (fun _=>128),if_pos u]
  let f:=fun (x:Nat)(a b:Axis)=>equal (on g x a) (on g x b)
  have r(a:Axis):total V (fun x=>total L (f x a))=total L (eqs (on g) a):=swapTotals _ _ _
  have q:=totalLe V _ _ (fun x _=>vertex L z (on g x))
  simp only [scale,add,const,vLen] at q
  rw [swapTotals V L,swapTotals V L] at q
  change 6*total L (dir (on g))≤256*4+total L (fun a=>total V (fun x=>total L (f x a))) at q
  simp only [r] at q
  rw [totalCong _ _ _ b,const,z] at q
  change total L (dir (on g))≤1066
  omega
end Common78
end

-- phase78/Join78.lean
section
namespace Join78
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
set_option maxHeartbeats 950000
set_option maxRecDepth 4900
def mass (u:Shape):=u.1.toNat+u.2.1.toNat+u.2.2.1.toNat+u.2.2.2.toNat
theorem massSum (E:Lab)(i j:Axis):census E i j mass=2*dir E i+2*dir E j:=by
  unfold census mass shape dir
  simp only [add]
  rw [repeatSum (fun x=>(E x i).toNat) j,repeatSum (fun x=>(E x j).toNat) i]
  omega
theorem low (g r:Graph)(i j:Axis)(ne:i≠j)(big:683≤edgeCount g)
    (odd:oddShores r i)(few:delta r g=3):294≤dir (on g) i+dir (on g) j:=by
  have h:=Common78.commonCost r i j ne odd
  have b:=Common78.split i j ne (dir (on g))
  have c:=Common78.split i j ne (dir (on (extras r g)))
  have z(t:Graph):total axes (dir (on t))=2*edgeCount t:=countG _
  rw [z] at b c
  have f(i:Axis):dir (on g) i≤dir (on r) i+dir (on (extras r g)) i:=by
    unfold dir;rw [←add];apply totalLe;intro x _
    rw [Budget76.extra]
    cases on g x i <;>cases on r x i <;>decide
  have m:=totalLe (common i j) _ _ (fun a _=> f a)
  rw [add]at m
  unfold delta at few
  omega
theorem diffCount (g h:Graph):total axes (dir (diff g h))=2*distance g h:=by
  have z(i:Axis):dir (diff g h) i= dir (on (extras g h)) i+dir (on (extras h g)) i:=by
    unfold dir;rw [←add];apply totalCong;intro x _
    simp only [diff,Budget76.extra];cases on g x i <;>cases on h x i <;>rfl
  rw [totalCong _ _ _ (fun a _=>z a),add]
  change totD _+totD _=_
  rw [countG,countG];unfold distance delta;omega
theorem noEven:NoEven:=by
  intro g r h i j ne sq big odd few dist evenH
  have t:=low g r i j ne big odd few
  have key:∀a b c d u v w z:Bool,solid (a,b,c,d)=0 → even (u,v,w,z)=true →
      mass (a,b,c,d)≤2+mass (a^^u,b^^v,c^^w,d^^z):=by decide +kernel
  have p(x:Nat)(hx:x∈V):mass (shape (on g) i j x)≤2+mass (shape (diff g h) i j x):=
      key _ _ _ _ _ _ _ _ (noSolid g sq i j ne x hx) (evenH x hx)
  have u:=totalLe _ _ _ p
  simp only [add,const,vLen]at u
  change census (on g) i j mass≤256*2+census (diff g h) i j mass at u
  rw [massSum,massSum]at u
  have e:=Common78.split i j ne (dir (diff g h))
  rw [diffCount]at e
  omega
end Join78
end

-- phase78/Orbit78.lean
section
namespace Orbit78
open Core75 Degree75 Shared78
set_option maxHeartbeats 650000
set_option maxRecDepth 4800
def walk :List Axis→(Nat→Nat)→Nat→Nat
  | [],w,x=>w x
  | a::l,w,x=>walk l w x+walk l w (step x a)

theorem shift (l:List Axis)(w:Nat→Nat)(x:Nat)(a:Axis):
    walk l (fun y=>w (step y a)) x=walk l w (step x a):=by
  induction l generalizing x with
  | nil=>rfl
  | cons b l ih=>simp only [walk,ih,commute x b a]
theorem invariant (l:List Axis)(w:Nat→Nat)(x:Nat)(a:Axis)(h:a∈l):
    walk l w (step x a)=walk l w x:=by
  induction l generalizing x with
  | nil=>simp at h
  | cons b l ih=>
    rcases List.mem_cons.mp h with e|e
    · subst b;simp only [walk,twice];omega
    simp only [walk,commute x a b,ih _ e]

theorem uniform (l:List Axis)(u x:Nat):walk l (fun _=>u) x=2^l.length*u:=by
  induction l generalizing x with
  | nil=>simp [walk]
  | cons _ _ ih=>simp only [walk,ih,List.length_cons,Nat.pow_succ,Nat.mul_two,Nat.add_mul]
theorem mix (l:List Axis)(f g:Nat→Nat)(x:Nat):
    walk l (fun y=>f y+g y) x=walk l f x+walk l g x:=by
  induction l generalizing x with
  | nil=>rfl
  | cons _ _ ih=>simp only [walk,ih];omega
theorem mono (l:List Axis)(f g:Nat→Nat)(bound:∀x,f x≤g x)(x:Nat):walk l f x≤walk l g x:=by
  induction l generalizing x with
  | nil=>exact bound x
  | cons _ _ ih=>exact Nat.add_le_add (ih _) (ih _)
theorem act (l:List Axis)(f g:Nat→Nat)(ok:∀x∈V,f x=g x)(x:Nat)(h:x∈V):walk l f x=walk l g x:=by
  induction l generalizing x with
  | nil=>exact ok x h
  | cons a _ ih=>simp only [walk,ih _ h,ih _ (small x a h)]
theorem times (l:List Axis)(f:Nat→Nat):
    total V (walk l f)=2^l.length*total V f:=by
  induction l with
  | nil=>simp [walk]
  | cons a l ih=>
    change total V (fun x=>walk l f x+walk l f (step x a))=_
    rw [add,repeatSum,ih,List.length_cons,Nat.pow_succ,Nat.mul_right_comm,Nat.mul_two]
theorem commuteSum (l:List Axis)(f:Nat→Nat→Nat)(x:Nat):
    walk l (fun w=>total V (fun y=>f y w)) x=total V (fun y=>walk l (f y) x):=by
  induction l generalizing x with
  | nil=>rfl
  | cons a l ih=>simp only [walk,ih,add]
def item (y u x:Nat):=if x=y then u else 0
theorem gap (l:List Axis)(a:Axis)(h:a∉l)(x y u:Nat)(ne:x.testBit a.val≠y.testBit a.val):
    walk l (item y u) x=0:=by
  induction l generalizing x with
  | nil=>simp [walk,item,show x≠y from fun c=>ne (by rw [c])]
  | cons b l ih=>
    have v:a∉l:=fun e=>h (List.mem_cons_of_mem _ e)
    have t:b≠a:=fun e=>h (by simp [e])
    have m:(step x b).testBit a.val≠y.testBit a.val:=by rw [Edge76.stay x b a t];exact ne
    rw [walk,ih v _ ne,ih v _ m]
theorem once (l:List Axis)(nd:l.Nodup)(x y u:Nat):walk l (item y u) x≤u:=by
  induction l generalizing x with
  | nil=>unfold walk item;split <;>omega
  | cons a l ih=>
    obtain ⟨v,n⟩:=List.nodup_cons.mp nd
    by_cases c:x.testBit a.val=y.testBit a.val
    · have m:(step x a).testBit a.val≠y.testBit a.val:=by rw [Edge76.bit,c];simp
      rw [walk,gap l a v _ _ _ m,Nat.add_zero];exact ih n x
    rw [walk,gap l a v _ _ _ c,Nat.zero_add];exact ih n _
theorem limited (l:List Axis)(nd:l.Nodup)(x:Nat)(h:x∈V)(f:Nat→Nat):walk l f x≤total V f:=by
  have un(y:Nat)(v:y∈V):f y=total V (fun t=>item t (f t) y):=by
    simp only [item,eq_comm (a:=y),pick V List.nodup_range,if_pos v]
  rw [act l _ _ un x h,commuteSum l (fun t=>item t (f t))]
  exact totalLe _ _ _ (fun y _=>once l nd x y _)
end Orbit78
end

-- phase78/Price78.lean
section
namespace Price78
set_option maxRecDepth 11500
set_option maxHeartbeats 5000000
def table : Nat→ List Nat
  | 0=>[0,0]
  | 1=>[0,1,0]
  | 2=>[0,2,2,2,0]
  | 3=>[0,3,4,5,4,5,4,3,0]
  | 4=>[0,4,6,8,8,10,10,10,8,10,10,10,8,8,6,4,0]
  | 5=>[0,5,8,11,12,15,16,17,16,19,20,21,20,21,20,19,16,19,20,21,20,21,20,19,16,17,16,15,12,11,8,5,0]
  | 6=>[0,6,10,14,16,20,22,24,24,28,30,32,32,34,34,34,32,36,38,40,40,42,42,42,40,42,42,42,40,40,38,36,32,36,38,40,40,42,42,42,40,42,42,42,40,40,38,36,32,34,34,34,32,32,30,28,24,24,22,20,16,14,10,6,0]
  | _=>[]
def p (n u:Nat):=(table n)[u]?.getD 0
theorem recurrence (n a b:Nat)(six:n<6)(a0:a≤2^n)(b0:b≤2^n):
    p (n+1) (a+b)≤p n a+p n b+(a-b)+(b-a):=by
  have k:∀d:Fin 6,∀u v:Fin (2^d.val+1),
     p (d.val+1) (u.val+v.val)≤p d.val u.val+p d.val v.val+(u.val-v.val)+(v.val-u.val):=by decide +kernel
  exact k ⟨n,six⟩ ⟨a,Nat.lt_succ_of_le a0⟩ ⟨b,Nat.lt_succ_of_le b0⟩
theorem small (u:Nat)(s:u≤64)(b:p 6 u ≤ 14):
    let v:=min u (64-u)
    14*v≤3*p 6 u ∧ (0<v→6≤p 6 u):=by
  have k:∀x:Fin 65,p 6 x.val≤14 →
     14*min x.val (64-x.val)≤3*p 6 x.val ∧ (0<min x.val (64-x.val)→6≤p 6 x.val):=by decide +kernel
  exact k ⟨u,by omega⟩ b
theorem medium (u:Nat)(s:u≤64)(b:p 6 u ≤ 26):
    3*min u (64-u)≤p 6 u:=by
  have k:∀x:Fin 65,p 6 x.val≤26 → 3*min x.val (64-x.val)≤p 6 x.val:=by decide +kernel
  exact k ⟨u,by omega⟩ b
end Price78
end

-- phase78/Boundary78.lean
section
namespace Boundary78
open Core75 Degree75 Shared78 Orbit78
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
def ct (l:List Axis)(f:Nat→Bool):=walk l (fun y=>(f y).toNat)
def rate (l:List Axis)(f:Nat→Bool)(y:Nat):=total l (fun i=>(slope f y i).toNat)
def bd (l:List Axis)(f:Nat→Bool):=walk l (rate l f)
theorem size (l:List Axis)(f:Nat→Bool)(x:Nat):ct l f x≤2^l.length:=by
  have j:=mono l _ (fun _=>1) (fun y=>show (f y).toNat≤1 by cases f y <;>decide) x
  rw [Orbit78.uniform,Nat.mul_one] at j
  exact j
theorem gap (l:List Axis)(f:Nat→Bool)(i:Axis)(x:Nat):
    ct l f x≤ct l f (step x i)+walk l (fun y=>(slope f y i).toNat) x:=by
  have h(y:Nat):(f y).toNat≤(f (step y i)).toNat+(slope f y i).toNat:=by
    unfold slope;cases f y <;>cases f (step y i) <;>decide
  have t:=mono l _ _ h x
  rw [mix,shift l (fun y=>(f y).toNat)] at t
  exact t
theorem symmetric (l:List Axis)(f:Nat→Bool)(i:Axis)(x:Nat):
    walk l (fun y=>(slope f y i).toNat) (step x i)=walk l (fun y=>(slope f y i).toNat) x:=by
  rw [←shift]
  simp only [slope,twice,Bool.xor_comm]
theorem lower (l:List Axis)(f:Nat→Bool)(n:l.length≤6)(x:Nat):
    2*Price78.p l.length (ct l f x)≤bd l f x:=by
  induction l generalizing x with
  | nil=>cases t:f x <;>simp [bd,ct,walk,t,Price78.p,Price78.table]
  | cons a l ih=>
    rw [List.length_cons] at n
    have h:=ih (by omega) x
    have j:=ih (by omega) (step x a)
    have z:=gap l f a x
    have b:=gap l f a (step x a)
    rw [twice,symmetric] at b
    let e:=fun y=>(slope f y a).toNat
    have eq:rate (a::l) f=(fun y=>e y+rate l f y):=rfl
    have s:bd (a::l) f x=bd l f x+bd l f (step x a)+2*walk l e x:=by
      unfold bd;rw [walk,eq,mix,mix]
      have v:walk l e (step x a)=walk l e x:=symmetric _ _ _ _
      omega
    have p:=Price78.recurrence l.length (ct l f x) (ct l f (step x a)) (by omega) (size _ _ _) (size _ _ _)
    rw [s,List.length_cons]
    change 2*Price78.p (l.length+1) (ct l f x+ct l f (step x a))≤_
    unfold e
    omega

theorem double (l:List Axis)(f:Nat→Bool):total V (rate l f)=2*part l (slope f):=by
  unfold rate part
  rw [swapTotals,←scale]
  apply totalCong;intro i _
  unfold Edge76.lower;rw [filtered]
  let p:=fun x=>if !x.testBit i.val then (slope f x i).toNat else 0
  have q(x:Nat):(slope f x i).toNat=p x+p (step x i):=by
    unfold p
    rw [Edge76.bit]
    cases x.testBit i.val <;>simp [slope,twice,Bool.xor_comm]
  rw [totalCong _ _ _ (fun x _=>q x),add,repeatSum]
  change _=2*total V p
  omega
end Boundary78
end

-- phase78/Shrink78.lean
section
namespace Shrink78
open Core75 Degree75 Shared78 Orbit78 Boundary78
set_option maxHeartbeats 700000
set_option maxRecDepth 4200
def select (l:List Axis)(f:Nat→Bool)(x:Nat):=if ct l f x≤32 then f x else !f x
theorem stable (l:List Axis)(f:Nat→Bool)(a:Axis)(h:a∈l)(x:Nat):
    slope f x a=slope (select l f) x a:=by
  have q:ct l f (step x a)=ct l f x:=invariant l _ x a h
  unfold slope select;rw [q]
  by_cases t:ct l f x≤32
  · simp [t]
  simp only [if_neg t]
  cases f x <;>cases f (step x a) <;>rfl
theorem counted (l:List Axis)(f:Nat→Bool)(n:l.length=6)(x:Nat):
    ct l (select l f) x=min (ct l f x) (64-ct l f x):=by
  have z(k:List Axis)(p:∀a∈k,a∈l)(y:Nat):ct k (select l f) y=
      if ct l f y≤32 then ct k f y else ct k (fun a=> !f a) y:=by
    induction k generalizing y with
    | nil=>
      change (select l f y).toNat=if ct l f y≤32 then (f y).toNat else (!f y).toNat
      unfold select;split <;>rfl
    | cons a k ih=>
      have h:ct l f (step y a)=ct l f y:=invariant l _ _ a (p _ (by simp))
      have w:=ih (fun b hb=>p b (List.mem_cons_of_mem _ hb))
      have r(f':Nat→Bool):ct (a::k) f' y=ct k f' y+ct k f' (step y a):=rfl
      simp only [r,w,h];split <;>rfl
  have j:ct l f x+ct l (fun a=> !f a) x=64:=by
    unfold ct;rw [←mix]
    have t(u:Nat):(f u).toNat+(!f u).toNat=1:=by cases f u <;>rfl
    simp only [t,Orbit78.uniform,n]
  rw [z l (fun _ h=>h) x]
  split <;>omega
theorem aggregate (l:List Axis)(nd:l.Nodup)(six:l.length=6)(f:Nat→Bool)
    (a b:Nat)(c:∀u≤64,Price78.p 6 u≤part l (slope f) → a*min u (64-u)≤b*Price78.p 6 u):
    a*volume (select l f)≤b*part l (slope f):=by
  have bound(x:Nat)(hx:x∈V):2*(a*ct l (select l f) x)≤b*bd l f x:=by
    have z:=Boundary78.lower l f (by omega) x
    have u:=limited l nd x hx (rate l f)
    rw [double] at u
    change bd l f x≤_ at u
    rw [six] at z
    have s:=Boundary78.size l f x
    rw [six]at s
    have q:=c (ct l f x) s (by omega)
    rw [←counted l f six x] at q
    have e:=Nat.mul_le_mul_left b z
    rw [Nat.mul_left_comm b 2] at e
    omega
  have v:=totalLe V _ _ bound
  simp only [scale,ct,bd,times,six,double] at v
  change 2*(a*(64*volume (select l f)))≤b*(64*(2*part l (slope f))) at v
  rw [Nat.mul_left_comm a 64, Nat.mul_left_comm b 64,Nat.mul_left_comm b 2] at v
  omega
theorem general (i j:Axis)(ne:i≠j)(f:Nat→Bool)(q:part (common i j) (slope f)≤26):
    ∃ t,potential i j (slope f) t ∧ Glue77.profile (volume t)≤part (common i j) (slope f) ∧
      (volume t=0 ∨ 2*volume t+4≤part (common i j) (slope f)):=by
  let L:=common i j
  have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have n:L.length=6:=Common78.size i j ne
  refine ⟨select L f,fun x _ a p=>stable L f a p x,?_⟩
  change part L _ ≤26 at q
  change Glue77.profile (volume (select L f))≤part L _ ∧ (volume (select L f)=0 ∨ 2*volume (select L f)+4≤part L _)
  have b:=aggregate L nd n f
  by_cases sm:part L (slope f)≤14
  · have h:=b 14 3 (fun u v e=>(Price78.small u v (by omega)).1)
    by_cases m:part L (slope f)<6
    · have w:=b 1 0 (fun u v e=>by have t:=(Price78.small u v (by omega)).2;omega)
      have t:volume (select L f)=0:=by omega
      simp [t,Glue77.profile]
    unfold Glue77.profile;repeat' first | omega | split
  have h:=b 3 1 (fun u v e=>by have p:=Price78.medium u v (by omega);omega)
  unfold Glue77.profile;repeat' first | omega | split
theorem shrink:Shrink:=by
  intro i j ne f q
  obtain ⟨t,a,b,_⟩:=general i j ne f (by omega)
  exact ⟨t,a,b⟩
end Shrink78
end

-- phase78/Unique78.lean
section
namespace Unique78
open Shared78 Core75 Fold75 Bound75 Repair75
theorem close (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:Repair3 g r i)(v:Repair3 g s j):
    ∃h,allOdd h ∧ distance g h≤12:=
  glued Shrink78.shrink Join78.noEven Common78.full g r s sq big i j ne u v
theorem unique (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (prior:∀h,allOdd h→13≤distance g h)
    (i j:Axis)(u:Repair3 g r i)(v:Repair3 g s j):i=j:=
  uniqueAxis Shrink78.shrink Join78.noEven Common78.full g r s sq big prior i j u v
end Unique78
end

-- phase78/Fiber78.lean
section
namespace Fiber78
open Core75 Degree75 Fold75 Orbit78
set_option maxHeartbeats 700000
set_option maxRecDepth 3900
def weight (b:Bool)(f:Nat→Nat)(x:Nat):=if Sectors76.label x=b then f x else 0
def sum (l:List Axis)(x:Nat)(b:Bool)(f:Nat→Nat):=walk l (weight b f) x
theorem addW (l:List Axis)(x:Nat)(b:Bool)(f g:Nat→Nat):
    sum l x b (fun y=>f y+g y)=sum l x b f+sum l x b g:=by
  unfold sum;rw [←mix];congr 1;funext y;unfold weight;split <;>simp
theorem turned (l:List Axis)(x:Nat)(b:Bool)(f:Nat→Nat)(a:Axis)(ha:a∈l):
    sum l x b (fun y=>f (step y a))=sum l x (!b) f:=by
  unfold sum
  rw [←invariant l (weight (!b) f) x a ha,←shift]
  congr 1;funext y
  unfold weight;rw [Sectors76.other]
  cases Sectors76.label y <;>cases b <;>rfl
theorem whole (l:List Axis)(x:Nat)(f:Nat→Nat):
    sum l x true f+sum l x false f=walk l f x:=by
  unfold sum;rw [←mix];congr 1;funext y;unfold weight;cases Sectors76.label y <;>simp
theorem length (l:List Axis)(x:Nat)(b:Bool)(n:l.length=6):
    sum l x b (fun _=>1)=32:=by
  have ex:∃a,a∈l:=by cases l with
    | nil=>simp at n
    | cons a _=>exact ⟨a,by simp⟩
  obtain ⟨a,ha⟩:=ex
  have s:=turned l x true (fun _=>1) a ha
  have z:=whole l x (fun _=>1)
  rw [uniform,n] at z
  change sum l x true (fun _=>1)=sum l x false (fun _=>1) at s
  cases b <;>omega
theorem factor (l:List Axis)(x:Nat)(b:Bool)(f:Nat→Nat)(m:Nat):
    sum l x b (fun y=>m*f y)=m*sum l x b f:=by
  induction l generalizing x with
  | nil=>simp [sum,weight,walk];split <;>simp
  | cons a l ih=>
    change sum l x b _+sum l (step x a) b _=m*(sum l x b _+sum l (step x a) b _)
    rw [ih,ih,Nat.mul_add]
theorem constant (l:List Axis)(x:Nat)(b:Bool)(n:l.length=6)(m:Nat):
    sum l x b (fun _=>m)=m*32:=by
  simpa only [Nat.mul_one,length _ _ _ n] using factor l x b (fun _=>1) m
theorem congrW (l:List Axis)(x:Nat)(b:Bool)(h:x∈V)(f g:Nat→Nat)(eq:∀y∈V,f y=g y):
    sum l x b f=sum l x b g:=by
  exact act l _ _ (fun y v=>by unfold weight;rw [eq y v]) x h
theorem switch (l:List Axis)(x:Nat)(b:Bool)(n:l.length=6)(k:List Axis)(f:Nat→Axis→Nat):
    sum l x b (fun y=>total k (f y))=total k (fun a=>sum l x b (fun y=>f y a)):=by
  induction k with
  | nil=>exact constant l x b n 0
  | cons a k ih=>
    change sum l x b (fun y=>f y a+total k (f y))=sum l x b (fun y=>f y a)+total k (fun a=>sum l x b (fun y=>f y a))
    rw [addW,ih]
theorem pair (l:List Axis)(n:l.length=6)(g:Graph)(a c:Axis)(ha:a∈l)(hc:c∈l)
    (odd:∀y∈V,even (shape (on g) a c y)=false)(x:Nat)(h:x∈V)(b:Bool):
    sum l x b (fun y=>equal (on g y a) (on g y c))=16:=by
  let f:=fun y=>equal (on g y a) (on g y c)
  have t(y:Nat)(v:y∈V):f y+f (step (step y a) c)=1:=by
    have d:∀u v w z:Bool,even (u,v,w,z)=false→equal u w+equal v z=1:=by decide +kernel
    unfold f;rw [same g (step y a) c,commute y a c,same]
    exact d _ _ _ _ (odd y v)
  have q:=congrW l x b h _ _ t
  rw [addW,turned l x b (fun y=>f (step y c)) a ha,turned l x (!b) f c hc,Bool.not_not,constant _ _ _ n] at q
  change sum l x b f=16;omega
end Fiber78
end

-- phase78/Six78.lean
section
namespace Six78
open Core75 Degree75 Fold75 Orbit78 Shared78 Bound75
open Fiber78
set_option maxRecDepth 5400
set_option maxHeartbeats 900000
def w (l:List Axis)(g:Graph)(x:Nat):=total l fun i=>(on g x i).toNat
theorem vertex (L:List Axis)(hn:L.length=6)(f:Axis→Bool):
    6*total L (fun a=>(f a).toNat)+4*charge (total L (fun a=>(f a).toNat)+1)=4+total L (fun a=>total L (fun b=>equal (f a) (f b))):=by
  let u:=total L (fun a=>(f a).toNat)
  let n:=total L (fun a=>(!f a).toNat)
  have w:u+n=6:=by
    unfold u n;rw [←add]
    have a(x:Axis):(f x).toNat+(!f x).toNat=1:=by cases f x <;>rfl
    simp [a,const,hn]
  have t (a:Axis):total L (fun b=>equal (f a) (f b))=u*(f a).toNat+n*(!f a).toNat:=by
    cases e:f a
    · simp [n,equal]
    · simp [u,equal]
  simp only [t,add,scale]
  change 6*u+4*charge (u+1)=4+(u*u+n*n)
  have b:∀x:Fin 7,6*x.val+4*charge (x.val+1)=4+(x.val*x.val+(6-x.val)*(6-x.val)):=by decide +kernel
  rw [show n=6-u by omega]
  exact b ⟨u,by omega⟩

theorem incidence (g:Graph)(l:List Axis)(nd:l.Nodup)(n:l.length=6)
    (odd:∀x∈V,∀a∈l,∀c∈l,a≠c→even (shape (on g) a c x)=false)
    (x:Nat)(hx:x∈V)(b:Bool):
    3*sum l x b (w l g)+2*sum l x b (fun y=>charge (w l g y+1))=400:=by
  let eq:=fun y a c=>equal (on g y a) (on g y c)
  have e(a:Axis)(ha:a∈l)(c:Axis)(hc:c∈l):
      sum l x b (fun y=>eq y a c)=16+if c=a then 16 else 0:=by
    by_cases h:c=a
    · subst c;simp [eq,equal,constant _ _ _ n]
    rw [if_neg h,Nat.add_zero]
    exact Fiber78.pair l n g a c ha hc (fun y h'=>odd y h' a ha c hc (Ne.symm h)) x hx b
  have v(a:Axis)(ha:a∈l):sum l x b (fun y=>total l (eq y a))=112:=by
    rw [switch l x b n,totalCong _ _ _ (e a ha),add,const,n,pick _ nd a (fun _=>16),if_pos ha]
  have m:sum l x b (fun y=>total l (fun a=>total l (eq y a)))=672:=by
    rw [switch l x b n,totalCong _ _ _ v,const,n]
  have t:=congrW l x b hx _ _ (fun y _=>vertex l n (on g y))
  change sum l x b (fun y=>6*w l g y+4*charge (w l g y+1))=
     sum l x b (fun y=>4+total l (fun a=>total l (eq y a))) at t
  simp only [addW,factor,constant _ _ _ n,m] at t
  omega
theorem cap (g:Graph)(i j:Axis)(ne:i≠j)(o:oddShores g i):
    total (common i j) (dir (on g))≤1056:=by
  let L:=common i j
  have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have n:L.length=6:=Common78.size i j ne
  have mem(a:Axis)(q:a∈L):a≠i:=by
    have b:decide (a≠i∧a≠j)=true:=(List.mem_filter.mp q).2
    exact (of_decide_eq_true b).1
  have lim(x:Nat)(hx:x∈V):walk L (w L g) x≤264:=by
    have b:=incidence g L nd n (fun u v a h c k d=>o u (List.mem_range.mp v) a c d (mem a h) (mem c k)) x hx
    have t:=b true;have z:=b false
    have u:=whole L x (w L g)
    omega
  have y:=totalLe _ _ _ lim
  rw [times,n,const,vLen]at y
  unfold w at y
  rw [swapTotals V L]at y
  change 64*total (common i j) (dir (on g))≤_ at y
  omega
end Six78
end

-- phase78/Twin78.lean
section
namespace Twin78
open Shared78 Core75 Degree75 Fold75 Repair75 Bound75 PairBase78 Join78
set_option maxHeartbeats 720000
set_option maxRecDepth 4300
theorem trim:ShrinkN 26:=by
  intro i j ne f h
  obtain ⟨t,k,_,q⟩:=Shrink78.general i j ne f h
  exact ⟨t,k,q⟩
theorem excludeEven:NoEvenN 26:=by
  intro g h i j ne sq big odd dist evenH
  have c:=Six78.cap h i j ne odd
  have part:=Common78.split i j ne (dir (on g))
  have z:total axes (dir (on g))=2*edgeCount g:=countG g
  have cmp(k:Axis):dir (on g) k≤dir (on h) k+dir (diff g h) k:=by
    unfold dir;rw [←add];apply totalLe;intro x _
    unfold diff;cases on g x k <;>cases on h x k <;>decide
  have d:=totalLe (common i j) _ _ (fun k _=>cmp k)
  rw [add] at d
  have key:∀a b c d u v w z:Bool,solid (a,b,c,d)=0 → even (u,v,w,z)=true →
      mass (a,b,c,d)≤2+mass (a^^u,b^^v,c^^w,d^^z):=by decide +kernel
  have p(x:Nat)(hx:x∈V):mass (shape (on g) i j x)≤2+mass (shape (diff g h) i j x):=
      key _ _ _ _ _ _ _ _ (noSolid g sq i j ne x hx) (evenH x hx)
  have u:=totalLe _ _ _ p
  simp only [add,const,vLen]at u
  change census (on g) i j mass≤256*2+census (diff g h) i j mass at u
  rw [massSum,massSum]at u
  have e:=Common78.split i j ne (dir (diff g h))
  rw [diffCount]at e
  omega

theorem stitch (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (upper:distance g r+distance g s≤26):
    ∃h,allOdd h ∧ distance g h+min 2 (more g r s i j)≤distance g r+distance g s:=
  paired 26 trim excludeEven g r s sq big i j ne u v upper
theorem pair (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j):
    min 27 (tau+min 2 (minority g i j)) ≤ distance g r+distance g s:=
  PairBase78.pair 26 trim excludeEven g r s sq big tau prior i j ne u v
theorem light (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (prior:∀h,allOdd h → 15≤distance g h)
    (k i j:Axis)(A:isA g k)(ne:i≠j)(ik:i≠k)(jk:j≠k)(u:oddShores r i)(v:oddShores s j):
    16 ≤ distance g r+distance g s:=
  PairBase78.light 26 trim excludeEven (by decide) g r s sq big prior k i j A ne ik jk u v
theorem equality (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (eq:distance g r+distance g s=tau)(bound:tau≤26):
    part (common i j) (diff g r)=0 ∧ part (common i j) (diff g s)=0 ∧
      ∃h,allOdd h ∧ distance g h=tau:=
  PairBase78.equality 26 trim excludeEven g r s sq big tau prior i j ne u v eq bound
end Twin78
end

-- phase78/Refine78.lean
section
namespace Refine78
open Shared78 Core75 Fold75 Degree75 PairBase78
set_option maxRecDepth 4200
set_option maxHeartbeats 950000
def p (u:Nat):=Price78.p 6 u
theorem tariffs (u:Nat)(h:u≤64):
    let c:=p u
    let v:=min u (64-u)
    (c≤15 → 14*v≤3*c) ∧ (c≤21 → 4*v≤c) ∧ (c≤23 → 11*v≤3*c):=by
  have z:∀k:Fin 65,let c:=p k.val
            let v:=min k.val (64-k.val)
            (c≤15 → 14*v≤3*c) ∧ (c≤21 → 4*v≤c) ∧ (c≤23 → 11*v≤3*c):=by decide +kernel
  exact z ⟨u,by omega⟩
theorem price (l d:Nat)(d0:d≤26)(a:3*l≤d)(b:d≤23→11*l≤3*d)(c:d≤21→4*l≤d)
    (e:d≤15→14*l≤3*d)(f:d<6→l=0):p l≤d:=by
  have z:∀x:Fin 9,∀y:Fin 27,let l:=x.val;let d:=y.val
         3*l≤d → (d≤23→11*l≤3*d)→(d≤21→4*l≤d)→(d≤15→14*l≤3*d)→(d<6→l=0)→ p l≤d:=by
    decide +kernel
  exact z ⟨l,by omega⟩ ⟨d,by omega⟩ a b c e f
theorem select (i j:Axis)(ne:i≠j)(f:Nat→Bool)(q:part (common i j) (slope f)≤26):
    ∃ t,potential i j (slope f) t ∧ volume t≤8 ∧
      3*volume t≤part (common i j) (slope f) ∧ p (volume t)≤part (common i j) (slope f):=by
  let L:=common i j
  have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have n:L.length=6:=Common78.size i j ne
  have b:=Shrink78.aggregate L nd n f
  change part L _≤26 at q
  have h:=b 3 1 (fun u v e=>by have t:=Price78.medium u v (by omega);omega)
  have q0:3*volume (Shrink78.select L f)≤part L (slope f):=by omega
  refine ⟨Shrink78.select L f,fun x _ a m=>Shrink78.stable L f a m x,by omega,q0,?_⟩
  change _ ≤ part L (slope f)
  refine price _ _ q q0 ?_ ?_ ?_ ?_
  · intro m
    exact b 11 3 (fun u v e=>(tariffs u v).2.2 (Nat.le_trans e m))
  · intro m
    have t:=b 4 1 (fun u v e=>by have h:4*min u (64-u)≤Price78.p 6 u:=(tariffs u v).2.1 (Nat.le_trans e m);omega)
    omega
  · intro m
    exact b 14 3 (fun u v e=>(tariffs u v).1 (Nat.le_trans e m))
  · intro m
    have w:=b 1 0 (fun u v e=>by have t:=(Price78.small u v (by omega)).2;omega)
    omega
end Refine78
end

-- phase78/BaseTri78.lean
section
namespace BaseTri78
open Core75 Fold75 Repair75 Shared78 Bound75
set_option maxHeartbeats 800000
set_option maxRecDepth 3900
def single (E:Lab)(a:Axis):=total (Edge76.lower a) fun x=>(E x a).toNat
def extra (i j k:Axis):=(common i j).filter (fun a=>a≠k)
def outside (i j k:Axis)(g r:Graph):=
  distance g r-single (diff g r) i-single (diff g r) j-single (diff g r) k
theorem parts (i j:Axis)(ne:i≠j)(g r:Graph):
    part (common i j) (diff g r)+single (diff g r) i+single (diff g r) j=distance g r:=by
  rw [←distEq];exact Common78.split i j ne _
theorem split (i j k:Axis)(ki:k≠i)(kj:k≠j)(E:Lab):
    part (extra i j k) E+single E k=part (common i j) E:=by
  let l:=common i j
  have nd:l.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have t:k∈l:=(memCommon _ _ _).mpr ⟨ki,kj⟩
  have s:total l (fun i=>if i=k then single E i else 0)=single E k:=by rw [pick _ nd,if_pos t]
  rw [←s]
  unfold part extra
  rw [filtered,←add]
  apply totalCong; intro a _;by_cases e:a=k <;>simp [single,e]
theorem extraPart (i j k:Axis)(ne:i≠j)(ki:k≠i)(kj:k≠j)(g r:Graph):
    part (extra i j k) (diff g r)=outside i j k g r:=by
  have a:=split i j k ki kj (diff g r)
  have b:=parts i j ne g r
  unfold outside;omega
theorem restore (i j k:Axis)(ne:i≠j)(ki:k≠i)(kj:k≠j)(g r:Graph):
    outside i j k g r+single (diff g r) k+single (diff g r) i+single (diff g r) j=distance g r:=by
  rw [←extraPart i j k ne ki kj,split i j k ki kj,parts i j ne]
theorem kept (g r:Graph)(i:Axis)(keep:agrees g r i):single (diff g r) i=0:=by
  unfold single
  have z(x:Nat)(h:x∈Edge76.lower i):(diff g r x i).toNat=0:=by
    simp [diff,keep x (List.mem_filter.mp h).1]
  rw [totalCong _ _ _ z,const,Nat.mul_zero]

def require (u:Nat):=max (Refine78.p u) (15+Refine78.p u/2-u)
structure Link (i j k:Axis)(g r s:Graph)(u:Nat):Prop where
  small:u≤8
  high:require u≤distance g r+distance g s
  left:15≤distance g s+single (diff g r) j+u
  right:15≤distance g r+single (diff g s) i+u
  spread:Refine78.p u≤outside i j k g r+outside i j k g s+u

theorem link (i j k:Axis)(ne:i≠j)(ki:k≠i)(kj:k≠j)(g r s:Graph)
    (sq:free g)(big:683≤edgeCount g)(prior:∀h,allOdd h→15≤distance g h)
    (u:oddShores r i)(v:oddShores s j)(keep:agrees g r i)(keep':agrees g s j)
    (cap:distance g r+distance g s≤26):∃l, Link i j k g r s l:=by
  let C:=common i j
  have t:=triangle r s g C
  have a:=parts i j ne g r
  have b:=parts i j ne g s
  rw [kept _ _ _ keep] at a
  rw [kept _ _ _ keep'] at b
  unfold C at t
  obtain ⟨w,hw⟩:=discrepancy _ _ _ _ u v
  have c:=eqC _ _ _ _ hw
  obtain ⟨f,hf,size,bd,lo⟩:=Refine78.select i j ne w (by omega)
  rw [←c] at bd lo
  have pot:potential i j (diff r s) f:=fun x hx d hd=>(hw _ hx _ hd).trans (hf _ hx _ hd)
  have rev:potential j i (diff s r) f:=by
    intro x hx d hd
    rw [commC] at hd
    simpa only [diff,Bool.xor_comm] using pot x hx d hd
  have e(x y:Axis)(st:x≠y)(R S:Graph)(o:oddShores R x)(q:oddShores S y)
      (p:potential x y (diff R S) f):
      15+part (common x y) (diff g R)≤distance g R+distance g S+volume f:=by
    have d:=cost g R S x y f
    have h:=shores R S x y f p o q
    rcases uniform _ _ _ st h.1 h.2 with ok|no
    · have l:=prior _ ok;omega
    by_cases short:distance g (stitch R S y f)≤26
    · exact (Twin78.excludeEven g _ x y st sq big h.1 short no).elim
    omega
  have l:=e i j ne r s u v pot
  have m:=e j i (Ne.symm ne) s r v u rev
  rw [commC]at m
  have cut:single (diff r s) k≤volume f:=by
    have eq:single (diff r s) k=single (slope f) k:=by
      apply totalCong;intro x hx
      rw [pot _ (List.mem_filter.mp hx).1 _ ((memCommon _ _ _).mpr ⟨ki,kj⟩)]
    rw [eq];exact slopeLe _ _
  have h:=triangle r s g (extra i j k)
  rw [extraPart i j k ne ki kj g r,extraPart i j k ne ki kj g s]at h
  have splitC:=split i j k ki kj (diff r s)
  refine ⟨volume f,size,?_,by omega,by omega,by omega⟩
  unfold require
  omega
end BaseTri78
end

-- phase75/Deletion75.lean
section
namespace Deletion75
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Sites75
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

theorem localBound (g r:Graph) (sq:free g) (k:Axis) (odd:oddShores r k)
    (x:Nat) (hx:x∈V) (a:Axis) (ak:a≠k) (yes:on g x a=true) (no:on r x a=false):
    atV (on r) x+atV (on r) (step x a) ≤ 7+2*delta g r+twin (shape (on r) k a x):=by
  let E:=on r
  let X:=on (extras g r)
  let y:=step x a
  let T:=twin (shape E k a x)
  have hy:y∈V:=small x a hx
  have xy:x≠y:=stepNe x a
  have nx:E x a=false:=no
  have ny:E y a=false:=(same _ _ _).trans no
  have z(j:Axis): (E x j).toNat+(E y j).toNat ≤
      (if j=a then 0 else 1)+(if j=a then 0 else dir X j)+
      (X (step x j) a).toNat+(if j=k then T else 0):=by
    by_cases e:j=a
    · subst j;simp [nx,ny]
    simp only [if_neg e]
    have c:=pair V List.nodup_range x y hx hy xy (fun i=>(X i j).toNat)
    change _+_≤dir X j at c
    have q:=sq x (List.mem_range.mp hx) a j (Ne.symm e)
    change ¬(_ ∧ _ ∧ on g y j=true ∧ _) at q
    cases u:E x j <;>cases v:E y j <;>try {simp <;>omega}
    cases w:E (step x j) a
    · by_cases jk:j=k
      · subst j
        have h:T=1:=by
          change (E x k && E y k && !E x a && !E (step x k) a).toNat=1
          simp [u,v,w,nx]
        simp [h];omega
      · have m:=odd x (List.mem_range.mp hx) a j (Ne.symm e) ak jk
        change even (E x a,E (step x j) a,E x j,E y j)=false at m
        simp [even,nx,u,v,w] at m
    · have t(b:Axis)(l:Nat)(present:E l b=true)(absent:on g l b=false):(X l b).toNat=1:=by
        change (E l b && !on g l b).toNat=1
        simp [present,absent]
      cases i:on g x j
      · have m:=t _ _ u i;simp;omega
      cases l:on g y j
      · have m:=t _ _ v l;simp;omega
      cases h:on g (step x j) a
      · have m:=t _ _ w h;simp;omega
      exact (q ⟨yes,i,l,h⟩).elim
  have u:=totalLe axes _ _ (fun j _=>z j)
  simp only [add,pick axes nodup k,if_pos (member k)] at u
  change atV E x+atV E y≤skip (fun _=>1) a+skip (dir X) a+
      total axes (fun j=>(X (step x j) a).toNat)+T at u
  have seven:=off (fun _=>1) a
  rw [const,axLen] at seven
  have t:=off (dir X) a
  change _+_=totD X at t
  have d:totD X=2*delta g r:=countG _
  have m:=gather (fun v=>(X v a).toNat) x hx
  change total axes (fun j=>(X (step x j) a).toNat)≤dir X a at m
  change atV E x+atV E y≤7+2*delta g r+T
  omega

theorem twoDeletions (g r:Graph) (sq:free g) (big:683≤edgeCount g)
    (k:Axis) (keep:agrees g r k) (odd:oddShores r k):2≤delta r g:=by
  have p:=sparseRepair g r sq big k keep odd
  obtain ⟨x,hx,a,ak,u,v⟩:=source g r k keep (by omega)
  have c:=cost g r sq k keep odd
  have d:=costTwin (on r) (same r) k a ak x hx
  have h:=localBound g r sq k odd x hx a ak u v
  have lower (i:Nat):5≤atV (on r) i+charge (atV (on r) i):=by
    have n:∀ v:Fin 5,5≤v.val+charge v.val:=by decide +kernel
    by_cases l:atV (on r) i<5
    · exact n ⟨_,l⟩
    · omega
  have f:=lower x
  have z:=lower (step x a)
  have w:=pair V List.nodup_range x (step x a) hx (small x a hx) (stepNe x a)
    (fun i=>charge (atV (on r) i))
  change _+_≤Q (on r) at w
  by_cases less:delta r g<2
  · omega
  · omega

def almost (g:Graph) (k:Axis):=∃r,agrees g r k ∧ oddShores r k ∧ delta r g≤1

theorem sharp (k:Axis) :
    (∀ g,free g → almost g k → edgeCount g≤682) ∧
     ∃ g,free g ∧ almost g k ∧ edgeCount g=682:=by
  constructor
  · rintro g sq ⟨r,keep,odd,few⟩
    by_cases h:683≤edgeCount g
    · have t:=twoDeletions g r sq h k keep odd
      omega
    · omega
  · obtain ⟨g,sq,⟨r,p,t,m⟩,e⟩:=(Repair75.sharp k).2
    exact ⟨g,sq,⟨r,p,t,by omega⟩,e⟩
end Deletion75
end

-- phase76/zero/Zero76.lean
section
namespace Zero76
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Sites75
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def pane (k a b:Axis) := a≠k ∧ b≠k ∧ a≠b
instance (k a b:Axis) : Decidable (pane k a b) := inferInstanceAs (Decidable (_≠_ ∧ _≠_ ∧ _≠_))
theorem six : ∀ k a:Axis, total axes (fun b=>if pane k a b then 1 else 0) ≤ 6:=by decide +kernel

def good (F:Lab) (k a b:Axis) (x:Nat) := if pane k a b then up (shape F a b x) else 0
def s (F:Lab) (k a:Axis) (x:Nat) := total axes (fun b=>good F k a b x)
def sumS (D F:Lab) (k:Axis) := total V fun x=>total axes fun a=>(D x a).toNat*s F k a x

theorem mirror (F:Lab) (k a b:Axis) (x:Nat):good F k b a x=good F k a b x:=by
  have u:∀ p q r t:Bool,up (r,t,p,q)=up (p,q,r,t):=by decide +kernel
  have m:pane k b a=pane k a b:=by simp only [pane,ne_eq,eq_comm (a:=b) (b:=a),and_left_comm]
  simp only [good,m];split <;>try rfl
  exact u _ _ _ _
theorem across (F:Lab) (st:steady F) (k a b:Axis) (x:Nat):
    good F k a b (step x b)=good F k a b x:=by
  have z:F (step (step x b) a) b=F (step x a) b:=by rw [commute,st]
  have u:∀ p q r t:Bool,up (q,p,r,t)=up (p,q,r,t):=by decide +kernel
  unfold good;split <;>try rfl
  simp only [shape,twice,z,st x b]
  exact u _ _ _ _

theorem cover (D F:Lab) (st:steady F) (k:Axis)
    (hit:∀ a b x,x∈V → good F k a b x≠0 →
      D x a=true ∨ D (step x b) a=true ∨ D x b=true ∨ D (step x a) b=true):
    horFaces F k up ≤ 4*sumS D F k :=by
  let L:=fun a b x=>(D x a).toNat*good F k a b x
  let B:=fun a b=>total V (L a b)
  have e(a b:Axis):hf F k up a b=total V (good F k a b):=by
    by_cases m:pane k a b
    · have n:¬(a=k∨b=k∨a=b):=by simp only [pane,ne_eq,←not_or] at m; simp_all
      simp only [hf,hor,if_neg n,census]
      apply totalCong;intro x _;simp [good,m]
    · have n:a=k∨b=k∨a=b:=by apply Classical.byContradiction;intro w;apply m;simpa [pane] using w
      simp only [hf,hor,if_pos n]
      rw [show good F k a b=(fun _=>0) from funext fun x=>by simp [good,m],const];simp
  have le(a b:Axis):hf F k up a b≤2*B a b+2*B b a:=by
    have p(x:Nat)(hx:x∈V):good F k a b x≤
        L a b x+L a b (step x b)+L b a x+L b a (step x a):=by
      by_cases zero:good F k a b x=0
      · omega
      rcases hit a b x hx zero with d|d|d|d <;>
        simp only [L,across F st, mirror F k a b,d,Bool.toNat_true,Nat.one_mul] <;>omega
    have t:=totalLe V _ _ p
    simp only [add,repeatSum] at t
    unfold B;rw [e];omega
  have u:=monoBox _ _ le
  simp only [plus,times] at u
  have v:box (fun a b=>B b a)=box B:=swapTotals axes axes _
  rw [v] at u
  have t:box B=sumS D F k:=by
    unfold B;rw [swapBox (fun x a b=>L a b x)]
    unfold box L sumS s;simp only [scale]
  change horFaces F k up ≤ 2*box B+2*box B at u
  omega

theorem crude (F:Lab) (k a:Axis) (x:Nat):s F k a x≤6:=by
  apply Nat.le_trans _ (six k a)
  apply totalLe;intro b _
  unfold good;split <;>try omega
  exact Bool.toNat_le _

theorem axisSize (D:Lab) (st:steady D) (x:Nat) (hx:x∈V) (a:Axis):
    2*(D x a).toNat≤dir D a:=by
  have h:=pair V List.nodup_range x (step x a) hx (small x a hx) (stepNe x a)
    (fun y=>(D y a).toNat)
  rw [st] at h
  change _≤dir D a at h
  omega

theorem degreeSize (D:Lab) (st:steady D) (x:Nat) (hx:x∈V):
    2*atV D x≤totD D:=by
  have h:=totalLe axes _ _ (fun a _=>axisSize D st x hx a)
  rw [scale] at h
  exact h

def flipped (D F:Lab):Lab:=fun x a=>D x a && !F x a
theorem flippedSteady (D F:Lab)(u:steady D)(v:steady F):steady (flipped D F):=by
  intro x a;unfold flipped;rw [u,v]

theorem smallScore (F:Lab) (k a:Axis) (x:Nat) (no:F x a=false):
    s F k a x ≤ 2+charge (atV F x):=by
  have bd:∀ b:Axis,good F k a b x+(F x b).toNat+(if b=a then 1 else 0)≤1:=by
    intro b;by_cases ab:b=a
    · subst b;simp [good,pane,no]
    simp only [if_neg ab,Nat.add_zero]
    by_cases p:pane k a b
    · have v:∀ u v w:Bool,up (false,u,v,w)+v.toNat≤1:=by decide +kernel
      simp only [good,if_pos p,shape,no]; exact v _ _ _
    · simp only [good,if_neg p,Nat.zero_add];exact Bool.toNat_le _
  have h:=totalLe axes _ _ (fun b _=>bd b)
  rw [add,add,const,axLen,pick axes nodup,if_pos (member a)] at h
  change s F k a x+atV F x+1≤8*1 at h
  have z:∀ i:Fin 8, 5≤i.val+charge i.val:=by decide +kernel
  have t:5≤atV F x+charge (atV F x):=z ⟨atV F x,by omega⟩
  omega

theorem overlap (E:Lab)(k a:Axis)(x:Nat)
    (ne:a≠k) (lo:10≤atV E x+atV E (step x a))
    (nf:fold E k x a=true)(yes:E x a=true):
    ∃ b,pane k a b ∧ E x b=true ∧ E (step x a) b=true:=by
  have cross:E x k≠E (step x a) k:=by
    intro e;simp [fold,ne,e,yes] at nf
  apply Classical.byContradiction;intro no
  have z(b:Axis):(E x b).toNat+(E (step x a) b).toNat≤1+(if b=a then 1 else 0):=by
    cases s:E x b <;>cases t:E (step x a) b <;>try {simp}
    by_cases m:b=a
    · simp [m]
    have bk:b≠k:=by intro p;subst b;exact cross (s.trans t.symm)
    exact (no ⟨b,⟨ne,bk,Ne.symm m⟩,s,t⟩).elim
  have m:=totalLe axes _ _ (fun b _=>z b)
  rw [add,add,const,axLen,pick axes nodup,if_pos (member a)] at m
  change atV E x+atV E (step x a)≤8*1+1 at m
  omega

theorem missing (F:Lab)(k a b:Axis)(x:Nat)(p:pane k a b)
    (bad:up (shape F a b x)=0):s F k a x≤5:=by
  have t(i:Axis):good F k a i x+(if i=b then 1 else 0)≤if pane k a i then 1 else 0:=by
    by_cases h:i=b
    · subst i;simp [good,p,bad]
    simp only [if_neg h,good,Nat.add_zero]
    split <;>try omega
    exact Bool.toNat_le _
  have t:=totalLe axes _ _ (fun i _=>t i)
  rw [add,pick axes nodup,if_pos (member b)] at t
  have v:=six k a
  unfold s
  omega

structure Pure (g r:Graph) (k:Axis):Prop where
  keep:agrees g r k
  odd:oddShores r k
  free:free g
  size:totD (on (extras r g))=4
  sub:∀ x∈V,∀ a,on g x a=false → on r x a=false

variable {g r:Graph} {k:Axis}

theorem present (p:Pure g r k)(x:Nat)(hx:x∈V)(a:Axis)
    (del:on (extras r g) x a=true): on g x a=true ∧ on r x a=false ∧ a≠k:=by
  change (on g x a && !on r x a)=true at del
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at del
  refine ⟨del.1,del.2,?_⟩
  intro e;subst a;have h:=p.keep x hx;simp_all

theorem intact (p:Pure g r k)(x:Nat)(hx:x∈V)(a:Axis)
    (same:on (extras r g) x a≠true):on g x a=on r x a:=by
  change (on g x a && !on r x a)≠true at same
  have h:=p.sub x hx a
  cases x₁:on g x a <;>cases x₂:on r x a <;> simp_all

theorem noUp (p:Pure g r k):horFaces (on g) k up=0:=by
  have val(a b:Axis):hf (on g) k up a b=0:=by
    by_cases no:a=k∨b=k∨a=b
    · simp [hf,hor,no]
    have m:pane k a b:=by simpa [pane] using no
    simp only [hf,hor,if_neg no,census]
    have z(x:Nat)(hx:x∈V):up (shape (on g) a b x)=0:=by
      have w:=noSolid g p.free a b m.2.2 x hx
      have y:=p.odd x (List.mem_range.mp hx) a b m.2.2 m.1 m.2.1
      have l:∀ i j u v:Bool,solid (i,j,u,v)=0 → up (i,j,u,v)≠0 →
          i=false ∧ j=false ∧ u=false ∧ v=false:=by decide +kernel
      by_cases ok:up (shape (on g) a b x)=0
      · exact ok
      obtain ⟨i,j,u,v⟩:=l _ _ _ _ w ok
      simp only [shape,p.sub x hx a i,p.sub _ (small x b hx) a j,
         p.sub x hx b u,p.sub _ (small x a hx) b v] at y
      contradiction
    rw [totalCong _ _ (fun _=>0) z,const];simp
  change box (hf (on g) k up)=0
  rw [show hf (on g) k up=(fun _ _=>0) from funext fun a=>funext (val a)]
  simp [box,const]

theorem weighted (p:Pure g r k):horFaces (fold (on g) k) k up≤
    4*sumS (on (extras r g)) (fold (on g) k) k:=by
  apply cover _ _ (stay _ (same g) k)
  intro a b x hx h
  by_cases m:pane k a b
  · simp only [good,if_pos m] at h
    apply Classical.byContradiction;intro no
    simp only [not_or] at no
    have y:=p.odd x (List.mem_range.mp hx) a b m.2.2 m.1 m.2.1
    have z:=parity (on g) k a b m.1 m.2.1 x
    have u:shape (on g) a b x=shape (on r) a b x:=by
      simp only [shape,intact p _ hx _ no.1,intact p _ (small x b hx) _ no.2.1,
         intact p _ hx _ no.2.2.1,intact p _ (small x a hx) _ no.2.2.2]
    rw [u,y] at z
    have v:∀ i j u v:Bool,even (i,j,u,v)=false → up (i,j,u,v)=0:=by decide +kernel
    exact h (v _ _ _ _ z)
  · simp [good,m] at h

theorem witness (p:Pure g r k)(lo:∀ x∈V,5≤atV (on g) x)
    (x:Nat)(hx:x∈V)(a:Axis)(del:on (extras r g) x a=true)(nf:fold (on g) k x a=true):
    ∃ b,pane k a b ∧ on g x b=true ∧ on g (step x a) b=true ∧
      on g (step x b) a=false ∧ (on (extras r g) x b=true ∨ on (extras r g) (step x a) b=true) ∧
      s (fold (on g) k) k a x≤5:=by
  obtain ⟨yes,no,ne⟩:=present p x hx a del
  have high:10≤atV (on g) x+atV (on g) (step x a):=Nat.add_le_add (lo x hx) (lo _ (small x a hx))
  obtain ⟨b,m,u,v⟩:=overlap (on g) k a x ne high nf yes
  have absent:on g (step x b) a=false:=by
    cases e:on g (step x b) a
    · rfl
    · exact (p.free x (List.mem_range.mp hx) a b m.2.2 ⟨yes,u,v,e⟩).elim
  refine ⟨b,m,u,v,absent,?_,?_⟩
  · apply Classical.byContradiction;intro n
    simp only [not_or] at n
    have z:=p.odd x (List.mem_range.mp hx) a b m.2.2 m.1 m.2.1
    simp only [shape,no,p.sub _ (small x b hx) _ absent,←intact p _ hx _ n.1,
      ←intact p _ (small x a hx) _ n.2,u,v] at z
    contradiction
  · apply missing _ _ _ _ _ m
    have l:∀ i j u v:Bool,even (i,j,u,v)=false → up (i,j,u,v)=0:=by decide +kernel
    have z:=parity (on g) k a b m.1 m.2.1 x
    have t:even (shape (on g) a b x)=false:=by simp [shape,yes,u,v,absent,even]
    exact l _ _ _ _ (z.trans t)

theorem three (D:Lab)(a b c:Axis)(ab:a≠b)(ac:a≠c)(bc:b≠c):
    dir D a+dir D b+dir D c≤totD D:=by
  have p:=totalLe axes (fun x=>(if x=a then dir D x else 0)+
    (if x=b then dir D x else 0)+(if x=c then dir D x else 0)) (dir D)
    (by intro x _;by_cases e:x=a <;>by_cases f:x=b <;>by_cases g:x=c <;>simp_all)
  simpa only [add,pick axes nodup,if_pos (member a),if_pos (member b),if_pos (member c),totD] using p

theorem someFlip (p:Pure g r k)(lo:∀ x∈V,5≤atV (on g) x)
    (x:Nat)(hx:x∈V)(a:Axis)(del:on (extras r g) x a=true):
    2≤totD (flipped (on (extras r g)) (fold (on g) k)):=by
  let D:=on (extras r g)
  let F:=fold (on g) k
  let J:=flipped D F
  have steadyJ:steady J:=flippedSteady D F (same _) (stay _ (same g) k)
  have pos (w:Nat)(hw:w∈V)(b:Axis)(u:D w b=true)(v:F w b=false):2≤totD J:=by
    have t:=axisSize J steadyJ w hw b
    have z:J w b=true:=by simp [J,flipped,u,v]
    have m:=one axes nodup b (member b) (dir J)
    change _≤totD J at m
    rw [z,Bool.toNat_true] at t
    omega
  cases i:F x a
  · exact pos x hx a del i
  obtain ⟨b,m,_,_,h,both,_⟩:=witness p lo x hx a del i
  have size (w:Nat)(hw:w∈V)(a:Axis)(u:D w a=true):2≤dir D a:=by
    have t:=axisSize D (same _) w hw a
    rw [u,Bool.toNat_true] at t
    omega
  have stepB (w:Nat)(hw:w∈V)(v:D w b=true)(no:on g (step w b) a=false):2≤totD J:=by
    cases j:F w b
    · exact pos w hw b v j
    obtain ⟨c,n,_,yes,_,e,_⟩:=witness p lo w hw b v j
    have ac:a≠c:=by intro u;subst c;rw [no] at yes;contradiction
    have z:=three D a b c m.2.2 ac n.2.2
    have l:=size x hx a del
    have t:=size w hw b v
    have u:2≤dir D c:=by
      rcases e with f|f
      · exact size w hw c f
      · exact size _ (small w b hw) c f
    have y:totD D=4:=p.size
    omega
  rcases both with u|u
  · exact stepB x hx u h
  · apply stepB _ (small x a hx) u
    rw [commute,same,h]

theorem weakS (D F:Lab) (k:Axis):sumS D F k≤6*totD D:=by
  have le(x:Nat)(a:Axis):(D x a).toNat*s F k a x≤6*(D x a).toNat:=by
    have h:=crude F k a x
    cases D x a <;>simp_all
  have h:=totalLe V _ _ (fun x _=>totalLe axes _ _ (fun a _=>le x a))
  simp only [scale] at h
  rw [countV]
  exact h

theorem strongS (p:Pure g r k)(lo:∀ x∈V,5≤atV (on g) x):
    let D:=on (extras r g)
    let F:=fold (on g) k
    sumS D F k+3*totD (flipped D F)≤20+2*Q F:=by
  let D:=on (extras r g)
  let F:=fold (on g) k
  let J:=flipped D F
  have u:totD D=4:=p.size
  have le(x:Nat)(hx:x∈V)(a:Axis):(D x a).toNat*s F k a x+3*(J x a).toNat ≤
      5*(D x a).toNat+charge (atV F x)*(D x a).toNat:=by
    cases d:D x a
    · simp [J,flipped,d]
    cases f:F x a
    · have z:=smallScore F k a x f
      simp [J,flipped,d,f];omega
    · obtain ⟨_,_,_,_,_,_,v⟩:=witness p lo x hx a d f
      change s F k a x≤5 at v
      simp [J,flipped,d,f];omega
  have row(x:Nat)(hx:x∈V):total axes (fun a=>(D x a).toNat*s F k a x)+3*atV J x ≤
      5*atV D x+2*charge (atV F x):=by
    have h:=totalLe axes _ _ (fun a _=>le x hx a)
    simp only [add,scale] at h
    change _+3*atV J x≤5*atV D x+charge (atV F x)*atV D x at h
    have y:=degreeSize D (same _) x hx
    have z:=Nat.mul_le_mul_left (charge (atV F x)) (show atV D x≤2 by omega)
    omega
  have h:=totalLe V _ _ row
  simp only [add,scale,←countV,u] at h
  exact h

theorem noPure (g r:Graph) (sq:free g) (big:683≤edgeCount g)
    (k:Axis) (keep:agrees g r k) (odd:oddShores r k)
    (two:delta r g=2) (zero:delta g r=0):False:=by
  let D:=on (extras r g)
  let F:=fold (on g) k
  have u:totD D=4:=by
    have v:totD D=2*delta r g:=countG _
    omega
  have p:Pure g r k:=by
    refine ⟨keep,odd,sq,u,?_⟩
    intro x hx a no
    cases e:on r x a
    · rfl
    let M:=on (extras g r)
    have h:M x a=true:=by change (on r x a && !on g x a)=true;simp [no,e]
    have t:=axisSize M (same _) x hx a
    rw [h,Bool.toNat_true] at t
    have l:=one axes nodup a (member a) (dir M)
    have c:totD M=2*delta g r:=countG _
    change _≤totD M at l
    omega
  have z:=identity g k
  dsimp only at z
  rw [noUp p,noVer g sq k] at z
  have w:=weighted p
  have h:64+56*Q (on g)+8*Q F≤4*sumS D F k:=by
    unfold F D
    omega
  have w:=weakS D F k
  have low:∀ x∈V,5≤atV (on g) x:=by
    intro x hx
    have a:=one V List.nodup_range x hx (fun t=>charge (atV (on g) t))
    change _≤Q (on g) at a
    have c:∀ i:Fin 5,0<charge i.val:=by decide +kernel
    by_cases v:atV (on g) x<5
    · have l:0<charge (atV (on g) x):=c ⟨_,v⟩
      omega
    · omega
  obtain ⟨x,hx,a,_,y,n⟩:=source g r k keep (by omega)
  have hit:D x a=true:=by change (on g x a && !on r x a)=true;simp [y,n]
  have b:2≤totD (flipped D F):=someFlip p low x hx a hit
  have t:sumS D F k+3*totD (flipped D F)≤20+2*Q F:=strongS p low
  omega
end Zero76

end

-- phase76/Problem76.lean
section
namespace Problem76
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
  two : delta r g=2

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

theorem limit (p:Instance):12*p.a+7*Q p.E+Q p.F+12*p.W ≤40:=by
  have q:=Budget76.cost p.g p.r p.sq p.k p.keep p.odd
  have n:=p.two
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
  obtain ⟨x,h,i,a,b,c⟩:=Sites75.source p.g p.r p.k p.keep (by rw [p.two];decide)
  obtain ⟨z,v,t,u⟩:=second (extras p.r p.g) (slot x i) (good _ _ h)
    (show 2≤delta p.r p.g by rw [p.two];decide)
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
end Problem76
end

-- phase76/meet/Meet76.lean
section
namespace Meet76
open Core75 Fold75 Edge76 Problem76
set_option maxRecDepth 6000
set_option maxHeartbeats 750000

theorem nils (p : Instance) (u : p.cut x i) (v : p.cut x j) (ne : i ≠ j) :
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

def blocks (p : Instance) (x : Nat) (i : Axis) (e : Key) :=
  ∃ d, p.overlap x i d ∧
    (e=slot x d ∨ e=slot (step x i) d ∨ e=slot (step x d) i)

private theorem shifted (x : Nat) (i j d b : Axis) (ne : i ≠ j)
    (h : d ≠ i) : slot (step x i) d ≠ slot (step x j) b := by
  intro eq
  rcases (points _ _ _ _ eq).2 with t | t
  · have q := congrArg (fun y : Nat => y.testBit i.val) t
    simp only [bit, Edge76.stay _ _ _ (Ne.symm ne)] at q
    cases a : x.testBit i.val <;> simp [a] at q
  · have q := congrArg (fun y : Nat => y.testBit i.val) t
    simp only [Edge76.stay _ _ _ h, bit, Edge76.stay _ _ _ (Ne.symm ne)] at q
    cases a : x.testBit i.val <;> simp [a] at q

theorem touches (p : Instance) (u : p.cut x i) (v : p.cut x j) (ne : i ≠ j)
    (first : blocks p x i e) (second : blocks p x j e) : e = slot x e.1 := by
  obtain ⟨d,h,r⟩ := first
  obtain ⟨b,k,s⟩ := second
  have dj : d ≠ j := by
    intro eq; subst d
    have a := h.2.2.1
    rw [v.2.2.2] at a
    contradiction
  have bi : b ≠ i := by
    intro eq; subst b
    have a := k.2.2.1
    rw [u.2.2.2] at a
    contradiction
  rcases r with r | r | r
  · subst e; rfl
  · rcases s with s | s | s
    · rw [s]; rfl
    · exact (shifted x i j d b ne h.1 (r.symm.trans s)).elim
    · exact (dj (congrArg Prod.fst (r.symm.trans s))).elim
  · rcases s with s | s | s
    · rw [s]; rfl
    · exact (bi (congrArg Prod.fst (s.symm.trans r))).elim
    · exact (ne (congrArg Prod.fst (r.symm.trans s))).elim

theorem incident (p : Instance) (u : p.cut x i) (v : p.cut x j) (ne : i ≠ j)
    (first : ∀ e, p.buy e → blocks p x i e)
    (second : ∀ e, p.buy e → blocks p x j e) :
    ∀ e, p.buy e → e = slot x e.1 :=
  fun e h => touches p u v ne (first e h) (second e h)

end Meet76
end

-- phase76/Pay76.lean
section
namespace Problem76.Instance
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
end Problem76.Instance
end

-- phase76/Charges76.lean
section
namespace Charges76
open Core75 Fold75 Degree75 Sites75

theorem num (E:Lab)(x:Nat):
    let d:=atV E x
    let c:=charge d
    5≤d+c ∧ 9≤2*d+c ∧ (d+c=5→4≤d ∧ d≤5) ∧
    (2*d+c=9→d≤4) ∧ (c=0→5≤d ∧ d≤6) ∧ (d=4→c=1) ∧ (d=5→c=0):=by
  have c:=splitCount (E x)
  change atV E x+_=8 at c
  have v:∀ d:Fin 9,let x:=d.val;let c:=charge x
    5≤x+c ∧ 9≤2*x+c ∧ (x+c=5→4≤x ∧ x≤5) ∧
    (2*x+c=9→x≤4) ∧ (c=0→5≤x ∧ x≤6) ∧ (x=4→c=1) ∧ (x=5→c=0):=by decide +kernel
  exact v ⟨atV E x,by omega⟩

def q (E:Lab)(x:Nat):=charge (atV E x)
def normal (E:Lab)(x:Nat):=5≤atV E x ∧ atV E x≤6
theorem bound (E:Lab)(l:List Nat)(n:l.Nodup)(h:∀ x∈l,x∈V):total l (q E)≤Q E:=by
  let M:=fun x y=>if y=x then q E y else 0
  have e:total l (q E)=total l (fun x=>total V (M x)):=by
    apply totalCong;intro a ha
    unfold M;rw [pick V List.nodup_range,if_pos (h a ha)]
  rw [e,swapTotals];apply totalLe;intro y _
  have t: (fun x=>M x y)=(fun x=>if x=y then q E y else 0):=by
    funext x;simp [M,eq_comm]
  change total l (fun x=>M x y)≤q E y
  rw [t,pick l n y];split <;>omega
theorem clean (E:Lab)(l:List Nat)(n:l.Nodup)(h:∀ x∈l,x∈V)
    (full:Q E≤total l (q E)) (x:Nat)(hx:x∈V)(ne:x∉l) : normal E x:=by
  have w:=bound E (x::l) (by simp [ne,n]) (by
    intro a ha;rcases List.mem_cons.mp ha with t|t
    · subst a;exact hx
    · exact h a t)
  change charge (atV E x)+total l (q E)≤Q E at w
  have m:=num E x
  dsimp only at m
  exact m.2.2.2.2.1 (by omega)
theorem cleanAll (E:Lab)(z:Q E=0) (x:Nat)(hx:x∈V):normal E x:=
  clean E [] (by simp) (by simp) (by simp [z]) x hx (by simp)
end Charges76

namespace Problem76.Instance
open Core75 Fold75 Degree75 Edge76 Charges76
def tight (p:Instance):=p.W=0 ∧ Q p.E+2*p.a=6
def sharp (p:Instance)(x:Nat)(i:Axis):=p.cross x i=1 ∧ p.arms x i=p.a
def disjoint (x:Nat)(i:Axis)(y:Nat)(j:Axis):=
    x≠y ∧ x≠step y j ∧ step x i≠y ∧ step x i≠step y j
def four (x:Nat)(i:Axis)(y:Nat)(j:Axis):=[x,step x i,y,step y j]
def triple (x:Nat)(i j:Axis):=[x,step x i,step x j]
theorem legal (p:Instance)(c:p.cut x i)(d:p.cut y j):
    ∀ t∈four x i y j,t∈V:=by
  intro t a
  simp only [four,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with e|e|e|e <;>subst t
  · exact c.1
  · exact small _ _ c.1
  · exact d.1
  · exact small _ _ d.1
theorem nodup (n:disjoint x i y j):(four x i y j).Nodup:=by
  simp [four,Sites75.stepNe,n.1,n.2.1,n.2.2.1,n.2.2.2]
theorem diff (n:disjoint x i y j):slot x i≠slot y j:=by
  intro bad;rcases (points _ _ _ _ bad).2 with e|e
  · exact n.1 e
  · exact n.2.2.1 e

theorem quota (p:Instance)(c:p.cut x i)(d:p.cut y j)(n:slot x i≠slot y j)
    (min:20≤atV p.E x+atV p.E (step x i)+atV p.E y+atV p.E (step y j)+
       p.nils x i+p.nils y j+Q p.E):
    p.tight ∧ p.sharp x i ∧ p.sharp y j:=by
  have l:=p.limit
  have t:=p.sumDeg c
  have u:=p.sumDeg d
  have q:=(p.pays c).1
  have r:=(p.pays d).1
  have a:=(p.crossMark x i).1
  have b:=(p.crossMark y j).1
  have m:=p.doubleMark c d n
  unfold tight sharp
  omega

def detail (p:Instance)(x:Nat)(i:Axis) :=
    p.sharp x i ∧ p.nils x i=0 ∧
    atV p.E x+q p.E x=5 ∧ atV p.E (step x i)+q p.E (step x i)=5

theorem separated (p:Instance)(c:p.cut x i)(d:p.cut y j)(n:disjoint x i y j) :
    p.tight ∧ p.detail x i ∧ p.detail y j ∧ Q p.E=total (four x i y j) (q p.E):=by
  have a(v:Nat):5≤atV p.E v+q p.E v:=(num p.E v).1
  have f:=a x;have b:=a (step x i);have g:=a y;have e:=a (step y j)
  have q0:=bound p.E _ (nodup n) (p.legal c d)
  have expand:total (four x i y j) (q p.E)=
      q p.E x+q p.E (step x i)+q p.E y+q p.E (step y j):=by
    simp [total,four,Nat.add_assoc]
  obtain ⟨u,v,w⟩:=p.quota c d (diff n) (by omega)
  have h:=p.sumDeg c;have j1:=p.sumDeg d
  refine ⟨u,⟨v,?_⟩,⟨w,?_⟩,?_⟩ <;>unfold tight at u <;>unfold sharp at v w <;>omega
end Problem76.Instance
end

-- phase76/Tight76.lean
section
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

end Problem76.Instance
end

-- phase76/meet/Incident76.lean
section

namespace Incident76
open Core75 Fold75 Degree75 Edge76 Charges76 Problem76 Repair75
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

private theorem different (x : Nat) {i j : Axis} (h : i ≠ j) :
    step x i ≠ step x j := fun eq => h (Sites75.inject x i j eq)

theorem star (p : Instance) (hx : x ∈ V) (touch : ∀ e, p.buy e → e=slot x e.1) :
    p.a = atV (on (extras p.g p.r)) x := by
  let H := extras p.g p.r
  change total axes (fun i => total (lower i) (fun t => w H (i,t))) =
    total axes (fun i => (on H x i).toNat)
  apply totalCong
  intro i _
  have hi : (slot x i).2 ∈ lower i := good x i hx
  have nd : (lower i).Nodup := List.nodup_range.filter _
  calc
    _ = total (lower i) (fun t => if t=(slot x i).2 then w H (i,t) else 0) := by
      apply totalCong
      intro t h
      by_cases q:t=(slot x i).2
      · rw [if_pos q]
      rw [if_neg q]
      cases z:value H (i,t)
      · simp [w,z]
      · exact (q (congrArg Prod.snd (touch (i,t) ⟨h,z⟩))).elim
    _ = (on H x i).toNat := by
      rw [pick _ nd, if_pos hi]
      change (value H (slot x i)).toNat=_
      rw [get]

private theorem blocks (p : Instance) (u : p.cut x i) (h : p.sharp x i) :
    ∀ e, p.buy e → Meet76.blocks p x i e := by
  intro e z
  obtain ⟨b,t,a⟩ := (p.pays u).2 h.2 e z
  exact ⟨b,t,a ▸ p.aimed x i b⟩

theorem impossible (p : Instance) (u : p.cut x i) (v : p.cut x j) (ne : i ≠ j) :
    False := by
  let l := Instance.triple x i j
  have unique : l.Nodup := by simp [l,Instance.triple,Sites75.stepNe,different x ne]
  have legal : ∀ t∈l, t∈V := by
    intro t ht
    simp only [l,Instance.triple,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with a|a|a <;> subst t
    · exact u.1
    · exact small _ _ u.1
    · exact small _ _ u.1
  have count := bound p.E l unique legal
  have expansion : total l (q p.E) = q p.E x + q p.E (step x i) + q p.E (step x j) := by
    simp [l,Instance.triple,total,Nat.add_assoc]
  have center : 9 ≤ 2*atV p.E x+q p.E x := (num p.E x).2.1
  have min (t) : 5 ≤ atV p.E t+q p.E t := (num p.E t).1
  have a:=min (step x i)
  have b:=min (step x j)
  have extra:=Meet76.nils p u v ne
  have diff : slot x i ≠ slot x j := fun h => ne (congrArg Prod.fst h)
  obtain ⟨hp,si,sj⟩:=p.quota u v diff (by omega)
  have flow:=hp.2
  have qi:=p.sumDeg u
  have qj:=p.sumDeg v
  rw [si.1,si.2] at qi
  rw [sj.1,sj.2] at qj
  have budget : Q p.E ≤ total l (q p.E) := by omega
  have low : atV p.E x ≤ 4 := (num p.E x).2.2.2.1
    (show 2*atV p.E x+q p.E x=9 by omega)
  have away : step x p.k ∉ l := by
    simp [l, Instance.triple, Ne.symm (Sites75.stepNe x p.k),
      different x (Ne.symm u.2.1), different x (Ne.symm v.2.1)]
  have high := (clean p.E l unique legal budget (step x p.k) (small x p.k u.1) away).2
  have allBuy := Meet76.incident p u v ne (blocks p u si) (blocks p v sj)
  have many := star p u.1 allBuy
  have lim := p.limit
  have pos : 0<p.a := by omega
  have up : p.E x p.k = true := by
    obtain ⟨t,loc,d,_,yes,no⟩:=Sites75.source p.r p.g p.k
      (fun z h => (p.keep z h).symm) pos
    have paid : p.buy (slot t d) := by
      refine ⟨good t d loc,?_⟩
      simp [get,Budget76.extra,yes,no]
    have ok:=p.paidTT hp _ paid
    rw [allBuy _ paid,Budget76.tt] at ok
    exact (Bool.and_eq_true_iff.mp ok).1
  have f:=p.losses hp x u.1 up
  change p.a=atV p.R x at many
  have left : 5 ≤ atV p.F x + q p.F x := (num p.F x).1
  have right : 5 ≤ atV p.F (step x p.k)+q p.F (step x p.k) := (num p.F (step x p.k)).1
  have both : q p.F x+q p.F (step x p.k) ≤ Q p.F :=
    Sites75.pair V List.nodup_range x (step x p.k) u.1 (small _ _ u.1)
      (Sites75.stepNe x p.k) (q p.F)
  omega

end Incident76
end

-- phase76/geometry/Actual76.lean
section
namespace Actual76
open Core75 Fold75 Edge76 Problem76 Problem76.Instance Budget76 Repair75
set_option maxHeartbeats 1500000

theorem buyTT (p:Instance) (u:p.tight) (b:p.buy e):TT p.r p.k e=true:=by
  have h:=Edge76.le (single e (uncharged p.g p.r p.k e)) (uncharged p.g p.r p.k) (by
    intro t _
    by_cases eqn:t=e <;> simp [single,eqn])
  rw [singles _ b.1] at h
  have v:=u.1
  change sum (uncharged p.g p.r p.k)+_=0 at v
  have w:uncharged p.g p.r p.k e=0:=by omega
  cases q:TT p.r p.k e <;> simp [uncharged,q,b.2] at *

theorem located (p:Instance) (c:p.cut x i)(s:p.sharp x i)(u:p.tight)
    (cx:p.E x p.k=true)(b:p.buy e):
    ∃d,Geometry76.pays p.r p.k x i d e ∧ e=p.payer x i d:=by
  obtain ⟨d,v,ev⟩:=(p.pays c).2 s.2 e b
  have n:=s.1
  unfold cross at n
  have zero:p.E (step x i) p.k=false:=by cases t:p.E (step x i) p.k <;>simp [t,cx] at *
  have tt1:=buyTT p u b
  refine ⟨d,⟨v.2.1,v.1,v.2.2.1,v.2.2.2,p.forces c v,?_⟩,ev⟩
  have a:target x i d e:=by rw [ev];exact p.aimed x i d
  rcases a with a|a|a
  · exact .inl a
  · change on p.r (step x i) p.k=false at zero
    simp [a,tt,zero] at tt1
  · exact .inr a

theorem pair {a b:Key} (p:Instance) (c:p.cut x i)(d:p.cut z j)(n:disjoint x i z j)
    (cx:p.E x p.k=true)(dz:p.E z p.k=true)(ha:p.buy a)(hb:p.buy b)(ne:a≠b):
    i≠j ∧ ∃m,m≠i ∧ m≠j ∧ m≠p.k ∧ step x m=z ∧
      ((a=slot x j ∧ b=slot z i) ∨ (b=slot x j ∧ a=slot z i)):=by
  obtain ⟨t,k,l,_⟩:=p.separated c d n
  obtain ⟨d1,v,a1⟩:=located p c k.1 t cx ha
  obtain ⟨d2,w,b1⟩:=located p c k.1 t cx hb
  obtain ⟨f1,u,a2⟩:=located p d l.1 t dz ha
  obtain ⟨f2,r,b2⟩:=located p d l.1 t dz hb
  have de:d1≠d2:=by intro e;rw [e] at a1;exact ne (a1.trans b1.symm)
  have fl:f1≠f2:=by intro e;rw [e] at a2;exact ne (a2.trans b2.symm)
  exact Geometry76.two (List.mem_range.mp c.1) n.1 n.2.1 n.2.2.1 n.2.2.2
    d.2.2.2 p.odd ne de fl v u w r

theorem identification {a:Key} (p:Instance)(c:p.cut x i)(s:p.sharp x i)(e:p.buy a)
    (ji:j≠i)(t:target x i j a):p.overlap x i j:=by
  obtain ⟨d,h,v⟩:=(p.pays c).2 s.2 a e
  have q:target x i d a:=by rw [v];exact p.aimed x i d
  rwa [tag x i d j a h.1 ji q t] at h

theorem form (p:Instance) (c:p.cut x i)(d:p.cut z j)(n:disjoint x i z j)
    (cx:p.E x p.k=true)(dz:p.E z p.k=true)(lo:2≤p.a):
    p.a=2 ∧ ∃ m, i≠j ∧ i≠m ∧ j≠m ∧ m≠p.k ∧ step x m=z ∧
      p.buy (slot x j) ∧ p.buy (slot z i) ∧
      p.overlap x i j ∧ p.overlap x i m ∧ p.overlap z j i ∧ p.overlap z j m:=by
  obtain ⟨a,va,_,sa⟩:=second (extras p.g p.r) (slot x i) (good x i c.1) lo
  obtain ⟨b,vb,ba,sb⟩:=second (extras p.g p.r) a va lo
  have ha:p.buy a:=⟨va,sa⟩
  have hb:p.buy b:=⟨vb,sb⟩
  obtain ⟨ij,m,mi,mj,mk,e,perm⟩:=pair p c d n cx dz ha hb (Ne.symm ba)
  have buys:p.buy (slot x j) ∧ p.buy (slot z i):=by
    rcases perm with t|t
    · rw [←t.1,←t.2];exact ⟨ha,hb⟩
    · rw [←t.1,←t.2];exact ⟨hb,ha⟩
  have only (o:Key)(h:p.buy o):o=slot x j ∨ o=slot z i:=by
    by_cases f:o=slot x j
    · exact .inl f
    obtain ⟨_,_,_,_,_,_,t⟩:=pair p c d n cx dz h buys.1 f
    rcases t with t|t
    · exact .inl t.1
    · exact .inr t.2
  have total:=Edge76.le (w (extras p.g p.r)) (fun t=>single (slot x j) 1 t+single (slot z i) 1 t) (by
    intro t vt
    cases h:value (extras p.g p.r) t
    · simp [w,h]
    · have g:=only t ⟨vt,h⟩
      simp only [w,h,Bool.toNat_true]
      rcases g with k|k <;>simp [k,single] <;>omega)
  rw [Edge76.plus,singles _ buys.1.1,singles _ buys.2.1] at total
  change p.a≤1+1 at total
  obtain ⟨_,k,l,_⟩:=p.separated c d n
  refine ⟨by omega,m,ij,Ne.symm mi,Ne.symm mj,mk,e,buys.1,buys.2,
    identification p c k.1 buys.1 (Ne.symm ij) (.inl rfl),
    identification p c k.1 buys.2 mi (.inr (.inr ?_)),
    identification p d l.1 buys.2 ij (.inl rfl),
    identification p d l.1 buys.1 mj (.inr (.inr ?_))⟩
  · rw [e]
  · rw [Geometry76.back e]
end Actual76
end

-- phase76/geometry/Degree276.lean
section
namespace Degree276
open Core75 Fold75 Degree75 Problem76 Problem76.Instance Edge76 Charges76
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
structure Data (p:Instance) (x:Nat) (i j m:Axis) : Prop where
  dx : atV p.E x=5
  dy : atV p.E (step x i)=4
  ux : atV p.E (step x p.k)=6
  uy : 5≤atV p.E (step (step x i) p.k)
  fx : 4≤atV p.F x
  fux : 4≤atV p.F (step x p.k)
  together : atV p.F x+atV p.F (step x p.k)=9
  fy : 5≤atV p.F (step x i)
  fuy : 5≤atV p.F (step (step x i) p.k)
  dj : atV p.E (step x j)=6
  fj : atV p.F (step x j)=5
  normals : ∀ b, b≠p.k → b≠i → b≠j → b≠m →
    5≤atV p.E (step x b) ∧ 5≤atV p.F (step x b) ∧ atV p.F (step x b)≤6

theorem other (k:Axis){t s:Nat}(b:t.testBit k.val=s.testBit k.val):step t k≠s:=by
  intro h
  have c:=bit t k
  rw [h,b] at c
  cases r:s.testBit k.val <;>simp [r] at c
theorem unstep {x z:Nat}(k:Axis)(e:step x k=step z k):x=z:=by
  rw [←twice x k,e,twice]
theorem gain (p:Instance)(t:p.tight)(hx:x∈V)(b:p.buy (slot x j)):
    atV p.F x+atV p.F (step x p.k)+2≤atV p.E x+atV p.E (step x p.k):=by
  have h: p.R x j=true:=(get _ _ _).symm.trans b.2
  have l:=Sites75.one axes Sites75.nodup j (Sites75.member j) (fun d=>(p.R x d).toNat)
  change (p.R x j).toNat≤atV p.R x at l
  rw [h] at l
  change 1≤atV p.R x at l
  have w:=p.paidTT t _ b
  rw [Budget76.tt,Bool.and_eq_true]at w
  have v:=p.losses t x hx w.1
  omega
theorem cost (p:Instance) (t:p.tight) (v:p.a=2): Q p.F≤2:=by
  have b:=Budget76.cost p.g p.r p.sq p.k p.keep p.odd
  change 24*edgeCount p.g+12*p.a+7*Q p.E+Q p.F+12*p.W≤_ at b
  have h:=p.large
  have s:=p.two
  have q:=t.2
  omega

theorem rates (E:Lab)(x:Nat):5≤atV E x+q E x:=(num E x).1
theorem contribution (p:Instance) (t:p.tight) (c:p.cut x i)(h:p.detail x i)
    (s:normal p.E (step x p.k))(b:p.buy (slot x j)):
    1≤q p.F x+q p.F (step x p.k):=by
  have a:=gain p t c.1 b
  have d:=h.2.2.1
  have e:=s.2
  have f:=rates p.F x
  have l:=rates p.F (step x p.k)
  omega
theorem values (p:Instance) (t:p.tight) (c:p.cut x i)(h:p.detail x i)
    (s:normal p.E (step x p.k))(b:p.buy (slot x j))
    (v:p.a=2)(r:q p.F x+q p.F (step x p.k)≤1):
    atV p.E x=5 ∧ atV p.E (step x i)=4 ∧ atV p.E (step x p.k)=6 ∧
    4≤atV p.F x ∧ 4≤atV p.F (step x p.k) ∧ atV p.F x+atV p.F (step x p.k)=9:=by
  have a:=gain p t c.1 b
  have d:=h.2.2.1
  have e:=s.2
  have f:=rates p.F x
  have l:=rates p.F (step x p.k)
  have m:=p.sumDeg c
  rw [h.1.1,h.1.2,h.2.1,v] at m
  omega
theorem prices (p:Instance)(c:p.cut x i)(d:p.cut z j)(n:disjoint x i z j)
    (val:p.a=2)(shore:x.testBit p.k.val=z.testBit p.k.val)
    (buyX:p.buy (slot x j))(buyZ:p.buy (slot z i)):
    (∀ y, y∈V → y.testBit p.k.val=x.testBit p.k.val → normal p.E (step y p.k)) ∧
    (∀ y, y∈V → y.testBit p.k.val=x.testBit p.k.val → y≠x → y≠z →
        normal p.F y ∧ normal p.F (step y p.k)) ∧
      q p.F x+q p.F (step x p.k)≤1:=by
  obtain ⟨t,a,b,w⟩:=p.separated c d n
  have ou (y:Nat)(hy:y∈V)(sh:y.testBit p.k.val=x.testBit p.k.val):normal p.E (step y p.k):=by
    have k1:=other p.k sh
    have k2:=other p.k (sh.trans (Edge76.stay x i p.k c.2.1).symm)
    have k3:=other p.k (sh.trans shore)
    have k4:=other p.k ((sh.trans shore).trans (Edge76.stay z j p.k d.2.1).symm)
    apply Charges76.clean _ _ (nodup n) (p.legal c d) (Nat.le_of_eq w) _ (small _ _ hy)
    simp [four,k1,k2,k3,k4]
  have r1:=contribution p t c a (ou _ c.1 rfl) buyX
  have r2:=contribution p t d b (ou _ d.1 shore.symm) buyZ
  have c1:disjoint x p.k z p.k:=⟨n.1,Ne.symm (other p.k shore.symm),other p.k shore,
    fun e=>n.1 (unstep p.k e)⟩
  have c2:∀ y∈four x p.k z p.k,y∈V:=by
    simp [four,c.1,d.1,small x p.k c.1,small z p.k d.1]
  have w2:=Charges76.bound p.F _ (nodup c1) c2
  have w3:=cost p t val
  have w4:total (four x p.k z p.k) (q p.F)=
      q p.F x+q p.F (step x p.k)+q p.F z+q p.F (step z p.k):=by
    simp [four,total,Nat.add_assoc]
  have c3:Q p.F≤total (four x p.k z p.k) (q p.F):=by omega
  refine ⟨ou,?_,by omega⟩
  intro y hy sh ne nz
  have go:=Charges76.clean p.F _ (nodup c1) c2 c3
  have s1:=other p.k sh
  have s2:=other p.k (sh.trans shore)
  have s3:=Ne.symm (other p.k sh.symm)
  have s4:=Ne.symm (other p.k (sh.trans shore).symm)
  have s5:step y p.k≠step x p.k:=fun z=>ne (unstep p.k z)
  have s6:step y p.k≠step z p.k:=fun z=>nz (unstep p.k z)
  exact ⟨go y hy (by simp [four,ne,nz,s3,s4]),
    go _ (small y p.k hy) (by simp [four,s1,s2,s5,s6])⟩

theorem doubleNormal (p:Instance)(u:normal p.E y)(v:normal p.E (step y p.k))
    (r:normal p.F y)(s:normal p.F (step y p.k))(t:p.tight)(h:y∈V)(b:p.buy (slot y j)):
    atV p.E y=6 ∧ atV p.F y=5:=by
  have c:=gain p t h b
  unfold Charges76.normal at u v r s
  omega
theorem measured (p:Instance)(c:p.cut x i)(d:p.cut z j)(n:disjoint x i z j)
    (_cx:p.E x p.k=true)(_dz:p.E z p.k=true)(val:p.a=2)
    (ij:i≠j)(_im:i≠m)(jm:j≠m)(mk:m≠p.k)(eq:step x m=z)
    (buyX:p.buy (slot x j))(buyZ:p.buy (slot z i)):Data p x i j m:=by
  obtain ⟨t,xi,_,full⟩:=p.separated c d n
  have sh:x.testBit p.k.val=z.testBit p.k.val:=by rw [←eq,Edge76.stay x m p.k mk]
  obtain ⟨ou,fo,smallCost⟩:=prices p c d n val sh buyX buyZ
  obtain ⟨dx,dy,ux,fx,fux,together⟩:=values p t c xi (ou _ c.1 rfl) buyX val smallCost
  have uy:= (ou _ (small x i c.1) (Edge76.stay x i p.k c.2.1)).1
  have yy:=fo _ (small x i c.1) (Edge76.stay x i p.k c.2.1) (Geometry76.different x i) n.2.2.1
  have near (b:Axis)(bk:b≠p.k)(bi:b≠i)(bm:b≠m):
      normal p.E (step x b) ∧ normal p.F (step x b) ∧ normal p.F (step (step x b) p.k):=by
    have loc:=small x b c.1
    have v1:=Geometry76.different x b
    have v2:step x b≠step x i:=fun h=>bi (Geometry76.one h)
    have v3:step x b≠z:=fun h=>bm (Geometry76.one (h.trans eq.symm))
    have v4:step x b≠step z j:=by
      intro h
      rw [←eq] at h
      exact Geometry76.diagonal (Ne.symm jm) h.symm
    have g:=Charges76.clean _ _ (nodup n) (p.legal c d) (Nat.le_of_eq full) _ loc
      (by simp [four,v1,v2,v3,v4])
    exact ⟨g,fo _ loc (Edge76.stay x b p.k bk) v1 v3⟩
  obtain ⟨v,r,s⟩:=near j d.2.1 (Ne.symm ij) jm
  have buyJ:p.buy (slot (step x j) j):=by rw [ends];exact buyX
  obtain ⟨dj,fj⟩:=doubleNormal p v (ou _ (small x j c.1) (Edge76.stay x j p.k d.2.1))
     r s t (small x j c.1) buyJ
  refine ⟨dx,dy,ux,uy,fx,fux,together,yy.1.1,yy.2.1,dj,fj,?_⟩
  intro b bk bi _ bm
  have z:=near b bk bi bm
  exact ⟨z.1.1,z.2.1.1,z.2.1.2⟩
end Degree276
end

-- phase75/construct/Arm75.lean
section
namespace Arm75

structure Arm where
  x : Bool
  b : Bool
  c : Bool
  u : Bool
  v : Bool

def allowed (bit : Bool) (a : Arm) : Prop :=
  (a.u = true → a.x ≠ a.b) ∧
  (a.u = true → a.v = true → xor (xor a.b a.c) bit = false)

def val (b : Bool) : Nat := if b then 1 else 0

def positive (bit : Bool) (a : Arm) : Nat :=
  val a.c + val (xor (!a.x) (!a.v)) + val (xor a.c (!a.v)) +
    if bit then val a.b + val (xor a.x a.u) else 0

def negative (bit : Bool) (a : Arm) : Nat :=
  if bit then val (xor a.b a.u) else val (!a.x)

theorem one (bit : Bool) (a : Arm) :
    allowed bit a → positive bit a ≤ negative bit a + 2 + val bit := by
  cases a with | mk x b c u v =>
    cases bit <;> cases x <;> cases b <;> cases c <;> cases u <;> cases v <;>
      unfold allowed positive negative val <;> decide

theorem many (bit : Bool) (l : List Arm) (hl : ∀ a ∈ l, allowed bit a) :
    (l.map (positive bit)).sum ≤ (l.map (negative bit)).sum + l.length * (2 + val bit) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have good := one bit a (hl a (by simp))
    have sub := ih (fun b h => hl b (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem impossible (bit : Bool) (l : List Arm) (size : l.length = 5)
    (hl : ∀ a ∈ l, allowed bit a)
    (gain : (l.map (negative bit)).sum + 11 + 5*val bit ≤ (l.map (positive bit)).sum) :
    False := by
  have h := many bit l hl
  rw [size] at h
  omega
def upperOdd (a : Arm) := val a.c
def lowerFoldU (a : Arm) := val (xor (!a.x) (!a.v))
def upperFoldU (a : Arm) := val (xor a.c (!a.v))
def lowerFoldT (a : Arm) := val (xor a.x a.u)
def upperT (a : Arm) := val a.b
def total (l : List Arm) (f : Arm → Nat) := (l.map f).sum

theorem additivity (bit : Bool) (l : List Arm) :
    total l (positive bit) = total l upperOdd + total l lowerFoldU + total l upperFoldU +
      if bit then total l upperT + total l lowerFoldT else 0 := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    cases bit <;> simp [total,upperOdd,lowerFoldU,upperFoldU,upperT,lowerFoldT,positive] at * <;> omega

theorem impossible_of_counts (bit : Bool) (l : List Arm) (size : l.length = 5)
    (hl : ∀ a ∈ l, allowed bit a)
    (hU : 5 ≤ total l upperOdd + 2*val bit)
    (hf : 5 ≤ total l upperFoldU + 2*val bit)
    (hx : 4 ≤ total l lowerFoldU)
    (hp : 4 ≤ total l upperT)
    (hq : 4 ≤ total l lowerFoldT)
    (hm : total l (negative bit) + val bit ≤ 3) :
    False := by
  apply impossible bit l size hl
  change total l (negative bit) + 11 + 5*val bit ≤ total l (positive bit)
  rw [additivity]
  cases bit <;> simp only [val, Bool.false_eq_true, ↓reduceIte] at * <;> omega
end Arm75
end

-- phase76/zero/Terminal176.lean
section
namespace Terminal176
open Core75 Fold75 Degree75 Bound75 Sites75
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

structure Data (E:Lab) (k i j:Axis) (x:Nat) : Prop where
  ti:E x k=true
  ui:E (step x i) k=false
  no:E x i=false
  full:solid (shape E k i (step x j))=1
  lx:E x j=true
  ly:E (step x i) j=true
  arms:∀ b,b≠k → b≠i → b≠j → E x b≠E (step x i) b
  disagree:∀ b,b≠k → E (step x b) k=true → E x b≠E (step x k) b
  nonempty:∀ b,b≠k → b≠i → b≠j → twin (shape E k i (step x b))=0
  dx:atV E x=4
  dy:atV E (step x i)=4
  ux:atV E (step x k)≤6
  uy:5≤atV E (step (step x i) k)
  fx:5≤atV (fold E k) x
  fy:5≤atV (fold E k) (step x i)
  fux:5≤atV (fold E k) (step x k)
  fuy:5≤atV (fold E k) (step (step x i) k)

def rest (k i j:Axis):=axes.filter (fun b=>decide (b≠k∧b≠i∧b≠j))
theorem remaining {k i j b:Axis}(hb:b∈rest k i j):b≠k ∧ b≠i ∧ b≠j:=by
  exact of_decide_eq_true (List.mem_filter.mp hb).2

theorem remove3 (k i j:Axis)(ik:i≠k)(jk:j≠k)(ij:i≠j)(f:Axis→Nat):
    total (rest k i j) f+f k+f i+f j=total axes f:=by
  have v(b:Axis):(if decide (b≠k ∧ b≠i ∧ b≠j) then f b else 0)+
    (if b=k then f b else 0)+(if b=i then f b else 0)+(if b=j then f b else 0)=f b:=by
    by_cases a:b=k <;>by_cases c:b=i <;>by_cases d:b=j <;>simp_all
  have z:=totalCong axes _ _ (fun b _=>v b)
  simp only [add,pick axes nodup,if_pos (member k),if_pos (member i),if_pos (member j)] at z
  unfold rest;rw [filtered];exact z

theorem foldArm (E:Lab)(k b:Axis)(x:Nat)(bk:b≠k):
    fold E k x b=xor (E x b) (if E x k then E (step x b) k else !(E (step x b) k)):=by
  simp only [fold,if_neg bk]
  cases E x b <;>cases E x k <;>cases E (step x b) k <;>rfl

theorem upperJoin (E:Lab)(st:steady E)(k b:Axis)(x:Nat):
    E (step (step x k) b) k=E (step x b) k:=by rw [commute,st]

theorem balanced {E:Lab}{k i j:Axis}{x:Nat}(st:steady E)(h:Data E k i j x):
    atV E (step x k)=6 ∧ atV (fold E k) (step x k)=5:=by
  have go(b:Axis):(fold E k x b).toNat+(fold E k (step x k) b).toNat=
      (E x b).toNat+(E (step x k) b).toNat:=by
    by_cases bk:b=k
    · simp [fold,bk]
    simp only [foldArm E k b _ bk,st x k,h.ti,upperJoin E st,↓reduceIte]
    cases u:E (step x b) k
    · simp
    · have d:=h.disagree b bk u
      cases l:E x b <;>cases v:E (step x k) b <;>simp_all
  have a:=totalCong axes _ _ (fun b _=>go b)
  simp only [add] at a
  change atV (fold E k) x+atV (fold E k) (step x k)=atV E x+atV E (step x k) at a
  have t:=h.dx;have u:=h.ux;have v:=h.fx;have w:=h.fux
  omega

def arm (E:Lab) (k i:Axis)(x:Nat)(b:Axis):Arm75.Arm :=
  ⟨E x b,E (step x k) b,E (step (step x i) k) b,E (step x b) k,E (step (step x i) b) k⟩

theorem allowed {r:Graph}{k i j:Axis}{x:Nat}(hx:x∈V)(ik:i≠k)
    (odd:oddShores r k)(h:Data (on r) k i j x)(b:Axis)(hb:b∈rest k i j):
    Arm75.allowed (on r (step x k) i) (arm (on r) k i x b):=by
  obtain ⟨bk,bi,bj⟩:=remaining hb
  constructor
  · exact h.disagree b bk
  intro u v
  change on r (step x b) k=true at u
  change on r (step (step x i) b) k=true at v
  have l:=odd x (List.mem_range.mp hx) i b (Ne.symm bi) ik bk
  have c:=h.arms b bk bi bj
  have t:∀ a b d:Bool,even (false,d,a,b)=false → a≠b → d=false:=by decide +kernel
  simp only [shape,h.no] at l
  have m:on r (step x b) i=false:=t _ _ _ l c
  have p:=h.nonempty b bk bi bj
  simp only [shape,u,commute x b i,v,m] at p
  have z:∀ a:Bool,twin (true,true,false,a)=0 → a=true:=by decide +kernel
  have q:on r (step (step x b) k) i=true:=z _ p
  have w:=odd _ (List.mem_range.mp (small x k hx)) i b (Ne.symm bi) ik bk
  simp only [shape,commute x k b,commute x k i,q] at w
  have e:∀ a b c:Bool,even (c,true,a,b)=false → xor (xor a b) c=false:=by decide +kernel
  exact e _ _ _ w

theorem terminal (E:Lab)(st:steady E)(k i j:Axis)(x:Nat)
    (ik:i≠k)(jk:j≠k)(ij:i≠j)(h:Data E k i j x)
    (oddUp:even (shape E i j (step x k))=false)
    (allow:∀ b∈rest k i j,Arm75.allowed (E (step x k) i) (arm E k i x b)):False:=by
  let y:=step x i
  let X:=step x k
  let Y:=step y k
  let F:=fold E k
  let bit:=E X i
  have up(x:Nat)(b:Axis):E (step (step x k) b) k=E (step x b) k:=upperJoin E st k b x
  have v:∀ a b c d:Bool, solid (a,b,c,d)=1 → a=true∧b=true∧d=true:=by decide +kernel
  have f:=h.full
  simp only [shape,commute x j i] at f
  obtain ⟨tx,ty,top⟩:=v _ _ _ _ f
  have tj:E X j=false:=by
    have m:=h.disagree j jk tx
    rw [h.lx] at m
    change true≠E X j at m
    cases e:E X j <;>simp_all
  have uj:E Y j=bit:=by
    have b:∀ a b:Bool,even (a,true,false,b)=false → b=a:=by decide +kernel
    simp only [shape,commute x k j,commute x k i,top] at oddUp
    change even (bit,true,E X j,E Y j)=false at oddUp
    rw [tj] at oddUp
    exact b _ _ oddUp
  have ll:E y i=false:=(st x i).trans h.no
  have uu:E Y i=bit:=by unfold Y y bit X;rw [commute,st]
  have sx:E X k=true:=(st x k).trans h.ti
  have sy:E Y k=false:=(st y k).trans h.ui
  have t₁:E (step X i) k=false:=(up x i).trans h.ui
  have t₂:E (step X j) k=true:=(up x j).trans tx
  have s₁:E (step y i) k=true:=by rw [show step y i=x from twice x i];exact h.ti
  have s₂:E (step Y i) k=true:=(up y i).trans s₁
  have s₃:E (step Y j) k=true:=(up y j).trans ty
  have uy:E y k=false:=h.ui
  have ly:E y j=true:=h.ly
  have lyj:E (step y j) k=true:=ty
  have xx:E X i=bit:=rfl
  let count (L:Lab)(t:Nat):=total (rest k i j) (fun b=>(L t b).toNat)
  have tally (L:Lab)(t:Nat):count L t+(L t k).toNat+(L t i).toNat+(L t j).toNat=atV L t:=
    remove3 k i j ik jk ij (fun b=>(L t b).toNat)
  have ft (t:Nat):F t k=E t k:=by simp [F,fold]
  have fa (t:Nat)(b:Axis)(bk:b≠k):F t b=xor (E t b)
        (if E t k then E (step t b) k else !(E (step t b) k)):=foldArm E k b t bk
  have px:=tally E X
  have py:=tally E Y
  have qx:=tally F X
  have qy:=tally F Y
  have z:=tally E y
  have fx:=tally F x
  have fy:=tally F y
  simp only [ft,fa _ i ik,fa _ j jk,sx,sy,xx,uu,tj,uj,uy,ll,ly,h.ti,h.ui,h.no,h.lx,
     tx,t₁,t₂,s₁,s₂,s₃,lyj,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.xor_false,
     Bool.xor_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false,Nat.add_zero] at px py qx qy z fx fy
  have ⟨e₁,e₂⟩:=balanced st h
  change atV E X=6 at e₁
  change atV F X=5 at e₂
  have b₁:5≤atV E Y:=h.uy
  have b₂:5≤atV F Y:=h.fuy
  have b₃:5≤atV F x:=h.fx
  have b₄:5≤atV F y:=h.fy
  have b₅:atV E y=4:=h.dy
  have cnt:5≤count E Y+2*bit.toNat ∧ 5≤count F Y+2*bit.toNat ∧
      4≤count F y ∧ 4≤count E X ∧ 4≤count F x ∧
      (if bit then count F X else count E y)+bit.toNat≤3:=by
    cases a:bit <;>simp only [a,Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,↓reduceIte] at px py qx qy z fx fy ⊢ <;>omega
  let l:=(rest k i j).map (arm E k i x)
  have len:l.length=5:=by
    have n:=remove3 k i j ik jk ij (fun _=>1)
    simp only [const,axLen] at n
    simp only [l,List.length_map];omega
  have al:∀ a∈l,Arm75.allowed bit a:=by
    intro a ha; obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    exact allow b hb
  have transCount (p:Arm75.Arm→Nat) (L:Lab) (v:Nat)
      (hp:∀ b∈rest k i j,p (arm E k i x b)=(L v b).toNat):
      Arm75.total l p=count L v:=by
    unfold Arm75.total l
    rw [List.map_map]
    exact totalCong _ _ _ hp
  have nat (b:Bool):Arm75.val b=b.toNat:=by cases b <;>rfl
  have comp(b:Axis)(hb:b∈rest k i j):(!E x b)=E y b:=by
    obtain ⟨a,c,d⟩:=remaining hb
    have n:E x b≠E y b:=h.arms b a c d
    have g:∀ a b:Bool,a≠b→(!a)=b:=by decide +kernel
    exact g _ _ n
  have rule(b:Axis)(hb:b∈rest k i j):
      F x b=xor (E x b) (E (step x b) k) ∧
      F y b=xor (!E x b) (!E (step y b) k) ∧
      F X b=xor (E X b) (E (step x b) k) ∧
      F Y b=xor (E Y b) (!E (step y b) k):=by
    have t:E (step X b) k=E (step x b) k:=up x b
    have u:E (step Y b) k=E (step y b) k:=up y b
    simp [fa _ b (remaining hb).1,t,u,sx,sy,h.ti,uy,comp b hb]
  have c₁:=transCount Arm75.upperOdd E Y (fun b _=>nat (E Y b))
  have c₂:=transCount Arm75.upperT E X (fun b _=>nat (E X b))
  have c₃:=transCount Arm75.lowerFoldT F x (by
    intro b hb;rw [(rule b hb).1];exact nat _)
  have c₄:=transCount Arm75.lowerFoldU F y (by
    intro b hb;rw [(rule b hb).2.1];exact nat _)
  have c₅:=transCount Arm75.upperFoldU F Y (by
    intro b hb;rw [(rule b hb).2.2.2];exact nat _)
  have c₆:Arm75.total l (Arm75.negative bit)=(if bit then count F X else count E y):=by
    cases bit
    · apply transCount
      intro b hb;rw [←comp b hb];exact nat _
    · apply transCount
      intro b hb;rw [(rule b hb).2.2.1];exact nat _
  apply Arm75.impossible_of_counts bit l len al <;>
    simp only [nat,c₁,c₂,c₃,c₄,c₅,c₆] <;>omega

theorem impossible (r:Graph)(k i j:Axis)(x:Nat)(hx:x∈V)(ik:i≠k)(jk:j≠k)(ij:i≠j)
    (odd:oddShores r k)(h:Data (on r) k i j x):False:=by
  exact terminal _ (same r) k i j x ik jk ij h
    (odd _ (List.mem_range.mp (small x k hx)) i j ij ik jk)
    (allowed hx ik odd h)
end Terminal176

end

-- phase76/zero/Site76.lean
section
namespace Terminal276
open Core75 Fold75 Degree75 Bound75 Sites75 Field76 Terminal176
set_option maxRecDepth 5500
set_option maxHeartbeats 800000

structure Site (E:Lab) (k i j m:Axis) (x:Nat) : Prop where
  ti:E x k=true
  ui:E (step x i) k=false
  no:E x i=false
  full:solid (shape E k j x)=1
  ly:E (step x i) j=true
  bridge:E x m=true
  lyM:E (step x i) m=true
  upM:E (step x k) m=false
  arms:∀ b,b≠k→b≠i→b≠j→b≠m→E x b≠E (step x i) b
  disagree:∀ b,b≠k→b≠i→b≠j→b≠m→E (step x b) k=true→E x b≠E (step x k) b
  nonempty:∀ b,b≠k→b≠i→b≠j→b≠m→twin (shape E k i (step x b))=0
  dx:atV E x=5
  dy:atV E (step x i)=4
  ux:atV E (step x k)=6
  uy:5≤atV E (step (step x i) k)
  fx:4≤atV (fold E k) x
  fux:4≤atV (fold E k) (step x k)
  together:atV (fold E k) x+atV (fold E k) (step x k)=9
  fy:5≤atV (fold E k) (step x i)
  fuy:5≤atV (fold E k) (step (step x i) k)
  dj:atV E (step x j)=6
  fj:atV (fold E k) (step x j)=5
  normals:∀ b,b≠k→b≠i→b≠j→b≠m→5≤atV E (step x b) ∧
     5≤atV (fold E k) (step x b) ∧ atV (fold E k) (step x b)≤6

structure Ax (k i j m:Axis):Prop where
  ik:i≠k
  jk:j≠k
  mK:m≠k
  ij:i≠j
  im:i≠m
  jm:j≠m

def R (k i j m:Axis):=(H k).filter (fun b=>decide (b≠i∧b≠j∧b≠m))
theorem other {b k i j m:Axis}(hb:b∈R k i j m):b≠k∧b≠i∧b≠j∧b≠m:=
  ⟨HM.mp (List.mem_filter.mp hb).1,of_decide_eq_true (List.mem_filter.mp hb).2⟩
theorem sep {k i j m:Axis}(ax:Ax k i j m)(f:Axis→Nat):
    total (R k i j m) f+f i+f j+f m=total (H k) f:=by
  have ij:=ax.ij;have im:=ax.im;have jm:=ax.jm
  have v(b:Axis):(if decide (b≠i ∧ b≠j ∧ b≠m) then f b else 0)+
    (if b=i then f b else 0)+(if b=j then f b else 0)+(if b=m then f b else 0)=f b:=by
    by_cases a:b=i <;>by_cases c:b=j <;>by_cases d:b=m <;>simp_all
  have z:=totalCong (H k) _ _ (fun b _=>v b)
  simp only [add,pick (H k) (HN k),if_pos (HM.mpr ax.ik),if_pos (HM.mpr ax.jk),if_pos (HM.mpr ax.mK)] at z
  unfold R;rw [filtered];exact z
theorem four {k i j m:Axis}(ax:Ax k i j m):(R k i j m).length=4:=by
  have v:=sep ax (fun _=>1)
  simp only [const,HL] at v
  omega

variable {E:Lab}{k i j m:Axis}{x:Nat}
def z (R:List Axis)(E:Lab)(x:Nat):=total R (fun b=>(E x b).toNat)
def u (R:List Axis)(E:Lab)(k:Axis)(x:Nat):=total R (fun b=>(E (step x b) k).toNat)

theorem away (ax:Ax k i j m)(h:Site E k i j m x)(od:Odd E k x)(b:Axis)(hb:b∈R k i j m):
    E (step x b) i=false:=by
  obtain ⟨bk,bi,bj,bm⟩:=other hb
  have l:=od i (HM.mpr ax.ik) b (HM.mpr bk) (Ne.symm bi)
  have c:=h.arms b bk bi bj bm
  have t:∀ a b d:Bool,even (false,d,a,b)=false → a≠b → d=false:=by decide +kernel
  simp only [shape,h.no] at l
  exact t _ _ _ l c

theorem allow (ax:Ax k i j m)(h:Site E k i j m x)(od:Odd E k x)(ou:Odd E k (step x k))
    (b:Axis)(hb:b∈R k i j m):
    Arm75.allowed (E (step x k) i) (arm E k i x b):=by
  obtain ⟨bk,bi,bj,bm⟩:=other hb
  constructor
  · exact h.disagree b bk bi bj bm
  intro t v
  change E (step x b) k=true at t
  change E (step (step x i) b) k=true at v
  have p:=h.nonempty b bk bi bj bm
  simp only [shape,t,commute x b i,v,away ax h od b hb] at p
  have l:∀ a:Bool,twin (true,true,false,a)=0 → a=true:=by decide +kernel
  have q:E (step (step x b) k) i=true:=l _ p
  have w:=ou i (HM.mpr ax.ik) b (HM.mpr bk) (Ne.symm bi)
  simp only [shape,commute x k b,commute x k i,q] at w
  have e:∀ a b c:Bool,even (c,true,a,b)=false → xor (xor a b) c=false:=by decide +kernel
  exact e _ _ _ w

theorem rule (st:steady E)(h:Site E k i j m x)(b:Axis)(hb:b∈R k i j m):
    let y:=step x i
    let X:=step x k
    let Y:=step y k
    let F:=fold E k
    E y b=(!E x b) ∧
    F x b=xor (E x b) (E (step x b) k) ∧
    F y b=xor (!E x b) (!E (step y b) k) ∧
    F X b=xor (E X b) (E (step x b) k) ∧
    F Y b=xor (E Y b) (!E (step y b) k):=by
  obtain ⟨bk,bi,bj,bm⟩:=other hb
  have n:=h.arms b bk bi bj bm
  have g:∀ a b:Bool,a≠b→(!a)=b:=by decide +kernel
  have eq:=g _ _ n
  simp [foldArm E k b _ bk,st x k,st (step x i) k,upperJoin E st,h.ti,h.ui,eq]

theorem fullBits (h:Site E k i j m x):E (step x j) k=true ∧ E x j=true ∧ E (step x k) j=true:=by
  have v:∀ a b c d:Bool,solid (a,b,c,d)=1→b=true ∧ c=true ∧ d=true:=by decide +kernel
  exact v _ _ _ _ h.full

theorem weigh (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (od:Odd E k x)(ou:Odd E k (step x k)):
    let W:=R k i j m
    let y:=step x i
    let X:=step x k
    let Y:=step y k
    let F:=fold E k
    let bit:=E X i
    z W E Y+z W F y+z W F Y+(if bit then z W E X+z W F x else 0)≤
       (if bit then z W F X else z W E y)+8+4*bit.toNat:=by
  dsimp only
  have nat (b:Bool):Arm75.val b=b.toNat:=by cases b <;>rfl
  have q(b:Axis)(hb:b∈R k i j m):
      (E (step (step x i) k) b).toNat+(fold E k (step x i) b).toNat+
      (fold E k (step (step x i) k) b).toNat+
      (if E (step x k) i then (E (step x k) b).toNat+(fold E k x b).toNat else 0)≤
      (if E (step x k) i then (fold E k (step x k) b).toNat else (E (step x i) b).toNat)+2+(E (step x k) i).toNat:=by
    have v:=Arm75.one _ _ (allow ax h od ou b hb)
    obtain ⟨p,q,t,w,n⟩:=rule st h b hb
    simp only [Arm75.positive,Arm75.negative,arm,nat] at v
    rw [p,q,t,w,n]
    exact v
  have v:=totalLe _ _ _ q
  cases c:E (step x k) i <;>simp only [c,Bool.false_eq_true,↓reduceIte,add,const,four ax,z] at v ⊢ <;>exact v

structure Info (E:Lab) (k i j m:Axis)(x:Nat):Prop where
  bit:E (step x k) i=true
  dx:atV (fold E k) x=4
  p:z (R k i j m) E x=2
  f:z (R k i j m) (fold E k) x=3
  g:z (R k i j m) (fold E k) (step x i)+2=atV (fold E k) (step x i)
  hi:4≤z (R k i j m) E (step (step x i) k)+z (R k i j m) (fold E k) (step (step x i) k)

theorem info (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (g:Site E k j i m (step x m)) (od:Odd E k x)(ou:Odd E k (step x k)):
    Info E k i j m x:=by
  let y:=step x i
  let X:=step x k
  let Y:=step y k
  let F:=fold E k
  let bit:=E X i
  let w:=E Y j
  let t:=E (step y j) k
  let wp:=xor w (!t)
  have up(x:Nat)(b:Axis):E (step (step x k) b) k=E (step x b) k:=upperJoin E st k b x
  obtain ⟨tx,lx,top⟩:=fullBits h
  obtain ⟨ty,_,br⟩:=fullBits g
  have tm:E (step y m) k=true:=by unfold y;rw [commute];exact ty
  have uj:E Y m=bit:=by
    have b:∀ a b:Bool,even (a,true,false,b)=false → b=a:=by decide +kernel
    have a:=ou i (HM.mpr ax.ik) m (HM.mpr ax.mK) ax.im
    simp only [shape,commute x k m,commute x k i,br,h.upM] at a
    exact b _ _ a
  have ll:E y i=false:=(st x i).trans h.no
  have uu:E Y i=bit:=by unfold Y y bit X;rw [commute,st]
  have sx:E X k=true:=(st x k).trans h.ti
  have sy:E Y k=false:=(st y k).trans h.ui
  have t₁:E (step X i) k=false:=(up x i).trans h.ui
  have t₂:E (step X j) k=true:=(up x j).trans tx
  have t₃:E (step X m) k=true:=(up x m).trans g.ti
  have s₁:E (step y i) k=true:=by rw [show step y i=x from twice x i];exact h.ti
  have s₂:E (step Y i) k=true:=(up y i).trans s₁
  have s₃:E (step Y j) k=t:=up y j
  have s₄:E (step Y m) k=true:=(up y m).trans tm
  have uy:E y k=false:=h.ui
  have ly:E y j=true:=h.ly
  have lm:E y m=true:=h.lyM
  have lyj:E (step y j) k=t:=rfl
  have xx:E X i=bit:=rfl
  have xxj:E X j=true:=top
  have xxm:E X m=false:=h.upM
  have yy:E Y j=w:=rfl
  let count:=z (R k i j m)
  have tally (L:Lab)(t:Nat):count L t+(L t i).toNat+(L t j).toNat+(L t m).toNat+(L t k).toNat=atV L t:=by
    have a:=sep ax (fun b=>(L t b).toNat)
    have c:=HV L k t
    change count L t+_+_+_=degH L k t at a
    omega
  have ft (t:Nat):F t k=E t k:=by simp [F,fold]
  have fa (t:Nat)(b:Axis)(bk:b≠k):F t b=xor (E t b)
        (if E t k then E (step t b) k else !(E (step t b) k)):=foldArm E k b t bk
  have px:=tally E X
  have py:=tally E Y
  have qx:=tally F X
  have qy:=tally F Y
  have p₁:=tally E x
  have p₂:=tally E y
  have fx:=tally F x
  have fy:=tally F y
  have v:∀b:Bool,xor true (!b)=b:=by decide +kernel
  simp only [ft,fa _ i ax.ik,fa _ j ax.jk,fa _ m ax.mK,sx,sy,xx,uu,uj,uy,ll,ly,lm,h.ti,h.ui,h.no,
     h.bridge,g.ti,tm,xxj,xxm,yy,lx,tx,t₁,t₂,t₃,s₁,s₂,s₃,s₄,lyj,Bool.false_eq_true,↓reduceIte,
     Bool.not_true,Bool.xor_false,Bool.xor_true,Bool.not_false,v,Bool.toNat_true,Bool.toNat_false,
     Nat.add_zero] at px py qx qy p₁ p₂ fx fy
  have xx₁:atV E X=6:=h.ux
  have xy₁:5≤atV E Y:=h.uy
  have ax₁:atV E x=5:=h.dx
  have ay₁:atV E y=4:=h.dy
  have bx₁:4≤atV F x:=h.fx
  have by₁:5≤atV F y:=h.fy
  have xy₂:5≤atV F Y:=h.fuy
  have c:atV F x+atV F X=9:=h.together
  have cost:count E Y+count F y+count F Y+(if bit then count E X+count F x else 0)≤
       (if bit then count F X else count E y)+8+4*bit.toNat:=weigh ax st h od ou
  have bounds:∀ w t:Bool,w.toNat+(xor w (!t)).toNat≤1+t.toNat:=by decide +kernel
  have n:=bounds w t;have q:=Bool.toNat_le t
  have claim:bit=true ∧ atV F x=4 ∧ count E x=2 ∧ count F x=3 ∧ count F y+2=atV F y ∧
      4≤count E Y+count F Y:=by
    cases a:bit <;>simp only [a,Bool.false_eq_true,↓reduceIte,Bool.toNat_true,Bool.toNat_false,
       true_and,false_and] at px py qx qy cost ⊢ <;> omega
  obtain ⟨a,b,c,d,e,f⟩:=claim
  exact ⟨a,b,c,d,e,f⟩

theorem singleton (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (q:Info E k i j m x)(od:Odd E k x)(ou:Odd E k (step x k)):
    u (R k i j m) E k x=1 ∧ ∀b∈R k i j m,E x b=true → E (step x b) k=false:=by
  let W:=R k i j m
  let y:=step x i
  let Y:=step y k
  let F:=fold E k
  let n:=fun b=>(!E x b && !E (step x b) k).toNat
  let t:=fun b=>(E x b && E (step x b) k).toNat
  have going(b:Axis)(hb:b∈W):
      (E Y b).toNat+(F Y b).toNat+(F y b).toNat ≤ 1+(E x b).toNat+2*n b ∧
      (E (step x b) k).toNat+2*n b+(F x b).toNat+(E x b).toNat=2 ∧
      (F x b).toNat+2*t b=(E x b).toNat+(E (step x b) k).toNat:=by
    have rule₁:=rule st h b hb
    have a:=allow ax h od ou b hb
    rw [q.bit] at a
    have check:∀ X B C u v:Bool,Arm75.allowed true ⟨X,B,C,u,v⟩ →
        C.toNat+(xor C (!v)).toNat+(xor (!X) (!v)).toNat≤1+X.toNat+2*(!X && !u).toNat ∧
        u.toNat+2*(!X && !u).toNat+(xor X u).toNat+X.toNat=2 ∧
        (xor X u).toNat+2*(X && u).toNat=X.toNat+u.toNat:=by unfold Arm75.allowed;decide +kernel
    unfold F Y y
    rw [rule₁.2.1,rule₁.2.2.1,rule₁.2.2.2.2]
    exact check _ _ _ _ _ a
  have w:=totalLe W _ _ (fun b hb=>(going b hb).1)
  have m₁:=totalCong W _ _ (fun b hb=>(going b hb).2.1)
  have m₂:=totalCong W _ _ (fun b hb=>(going b hb).2.2)
  have len:W.length=4:=four ax
  simp only [add,const,scale,len] at w m₁ m₂
  change z W E Y+z W F Y+z W F y≤4+z W E x+2*total W n at w
  change u W E k x+2*total W n+z W F x+z W E x=8 at m₁
  change z W F x+2*total W t=z W E x+u W E k x at m₂
  have p:z W E x=2:=q.p
  have f:z W F x=3:=q.f
  have g:z W F y+2=atV F y:=q.g
  have d:5≤atV F y:=h.fy
  have l:4≤z W E Y+z W F Y:=q.hi
  have f₁:u W E k x=1:=by omega
  refine ⟨f₁,?_⟩
  intro b hb yes
  have t₁:=one W (List.filter_sublist.nodup (HN k)) b hb t
  have t₂:t b=0:=by omega
  simp [t,yes] at t₂
  exact t₂
end Terminal276

end

-- phase76/zero/Terminal276.lean
section
namespace Terminal276
open Core75 Fold75 Degree75 Bound75 Sites75 Field76 Terminal176
set_option maxRecDepth 5500
set_option maxHeartbeats 800000

variable {E:Lab}{k i j m:Axis}{x:Nat}
def S (E:Lab)(k i j m:Axis)(x:Nat):=(R k i j m).filter (E x)
def high (E:Lab)(k i j m:Axis)(x:Nat):=total (S E k i j m x) (fun a=>degH E k (step x a))
def countBad (E:Lab)(k i j m:Axis)(x:Nat)(d:Axis):=total (S E k i j m x) (bad E x d)

theorem lenS (E:Lab)(k i j m:Axis)(x:Nat):(S E k i j m x).length=z (R k i j m) E x:=by
  have a:=const (S E k i j m x) 1
  rw [Nat.mul_one] at a
  rw [←a]
  unfold S z
  rw [filtered]
  apply totalCong
  intro b _
  cases E x b <;>rfl

theorem limit (ax:Ax k i j m)(od:Odd E k x):
    let n:=z (R k i j m) E x
    2*(countBad E k i j m x i+countBad E k i j m x m+high E k i j m x)+n*n≤15*n:=by
  have u:=clique E k x od i m ax.ik ax.mK ax.im (S E k i j m x)
    (List.filter_sublist.trans List.filter_sublist) (by
      intro a ha
      obtain ⟨l,v⟩:=List.mem_filter.mp ha
      have c:=other l
      exact ⟨c.2.1,c.2.2.2,v⟩)
  rw [lenS] at u
  exact u

theorem cost (ax:Ax k i j m)(st:steady E)(od:Odd E k x)
    (lo:∀b∈R k i j m,5≤atV E (step x b)) (mask:Axis→Nat)
    (bd:∀ b∈R k i j m,E x b=false → (E (step x b) k).toNat≤mask b):
    28+2*z (R k i j m) E x≤high E k i j m x+8+total (R k i j m) mask+
      value E k x i+value E k x j+value E k x m:=by
  have p(b:Axis)(hb:b∈R k i j m):value E k x b+2*(E x b).toNat≤
      (if E x b then degH E k (step x b) else 0)+2+mask b:=by
    unfold value
    cases v:E x b
    · have y:=lo b hb
      have w:=bd b hb v
      have t:=missing E k (step x b)
      have t' := HV E k (step x b)
      simp;omega
    · simp
  have q:=totalLe _ _ _ p
  simp only [add,scale,const,four ax,←filtered] at q
  change total (R k i j m) (value E k x)+2*z (R k i j m) E x≤
    high E k i j m x+8+total (R k i j m) mask at q
  have v:=sep ax (value E k x)
  rw [field E k x st od] at v
  omega

theorem price (E:Lab)(x:Nat)(k d:Axis):
    if E x d then value E k x d+(E (step x d) k).toNat=atV E (step x d)
    else value E k x d+atV E (step x d)=7+(E (step x d) k).toNat:=by
  have t:=missing E k (step x d)
  have l:=HV E k (step x d)
  cases h:E x d <;>simp [value,h] <;>omega

theorem clearBad (d:Axis)(zero:countBad E k i j m x d=0)
    (b:Axis)(hb:b∈R k i j m)(yes:E x b=true):E (step x b) d=true:=by
  have nb:b∈S E k i j m x:=List.mem_filter.mpr ⟨hb,yes⟩
  have l:=one (S E k i j m x) (List.filter_sublist.nodup (List.filter_sublist.nodup (HN k))) b nb (bad E x d)
  change _≤countBad E k i j m x d at l
  rw [zero] at l
  cases h:E (step x b) d <;>simp_all [bad]

theorem clearM (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (g:Site E k j i m (step x m)) (od:Odd E k x)(ou:Odd E k (step x k))
    (q:Info E k i j m x):
    countBad E k i j m x m=0:=by
  have d:countBad E k i j m x i=2:=by
    have t(b:Axis)(hb:b∈S E k i j m x):bad E x i b=1:=by
      simp [bad,away ax h od b (List.mem_filter.mp hb).1]
    unfold countBad;rw [totalCong _ _ (fun _=>1) t,const,lenS,q.p]
  have w:=limit ax od
  dsimp only at w
  rw [q.p,d] at w
  have lower(b:Axis)(hb:b∈R k i j m):5≤atV E (step x b):=by
    obtain ⟨a,b₁,c,d⟩:=other hb
    exact (h.normals b a b₁ c d).1
  have z:=cost ax st od lower (fun b=>(E (step x b) k).toNat) (fun _ _ _=>Nat.le_refl _)
  have n:= (singleton ax st h q od ou).1
  unfold u at n
  rw [q.p,n] at z
  have a:=price E x k i
  have b:=price E x k j
  have c:=price E x k m
  obtain ⟨t,l,_⟩:=fullBits h
  simp only [h.no,h.ui,h.dy,t,l,h.dj,h.bridge,g.dx,g.ti,
    Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Bool.toNat_true] at a b c
  omega

theorem exchange (k i j m:Axis):R k j i m=R k i j m:=by
  unfold R
  simp only [and_left_comm]

theorem badM (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (g:Site E k j i m (step x m)) (od:Odd E k x)(ou:Odd E k (step x k))
    (q:Info E k i j m x)(n:u (R k j i m) E k (step x m)=1):
    1≤countBad (fold E k) k i j m x m:=by
  have z:=clearM ax st h g od ou q
  have clean:∀ b∈R k i j m,E x b=true → E (step x b) k=false:=(singleton ax st h q od ou).2
  by_cases zero:countBad (fold E k) k i j m x m=0
  · have row(b:Axis)(hb:b∈R k i j m):(E x b).toNat≤(E (step (step x m) b) k).toNat:=by
      cases v:E x b
      · simp
      have t:=clearBad m z b hb v
      have c:=clean b hb v
      have d:fold E k x b=true:=by simp [fold,(other hb).1,h.ti,c,v]
      have w:=clearBad m zero b hb d
      simp only [fold,if_neg ax.mK,c,commute x b m,t] at w
      cases e:E (step (step x m) b) k <;>simp_all
    have y:=totalLe _ _ _ row
    rw [exchange k i j m] at n
    change Terminal276.z (R k i j m) E x ≤ u (R k i j m) E k (step x m) at y
    rw [q.p,n] at y
    omega
  · omega

theorem clearI (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (g:Site E k j i m (step x m)) (od:Odd E k x)(ou:Odd E k (step x k))
    (q:Info E k i j m x)(q':Info E k j i m (step x m))
    (n:u (R k j i m) E k (step x m)=1):
    countBad (fold E k) k i j m x i=0 ∧ atV (fold E k) (step x i)=5:=by
  let F:=fold E k
  have fo:Odd F k x:=by
    intro a ha b hb ne
    exact (parity E k a b (HM.mp ha) (HM.mp hb) x).trans (od a ha b hb ne)
  have w:=limit ax fo
  have count:z (R k i j m) F x=3:=q.f
  dsimp only at w;rw [count] at w
  have lower(b:Axis)(hb:b∈R k i j m):5≤atV F (step x b):=by
    obtain ⟨a,b₁,c,d⟩:=other hb
    exact (h.normals b a b₁ c d).2.1
  have ft(t:Nat):F t k=E t k:=by simp [F,fold]
  have clean:= (singleton ax st h q od ou).2
  have upper(b:Axis)(hb:b∈R k i j m)(no:F x b=false):(F (step x b) k).toNat≤0:=by
    by_cases v:E x b=true
    · simp [ft,clean b hb v]
    · have l:E x b=false:=Bool.eq_false_iff.mpr v
      simp [F,foldArm E k b x (other hb).1,h.ti,l] at no
      simp [ft,no]
  have l:=cost ax (stay E st k) fo lower (fun _=>0) upper
  change 28+2*z (R k i j m) F x≤high F k i j m x+8+total (R k i j m) (fun _=>0)+
      value F k x i+value F k x j+value F k x m at l
  rw [count,const,Nat.mul_zero] at l
  have a:=price F x k i
  have b:=price F x k j
  have c:=price F x k m
  obtain ⟨t,y,_⟩:=fullBits h
  have fi:F x i=false:=by simp [F,fold,ax.ik,h.ti,h.ui,h.no]
  have fj:F x j=false:=by simp [F,fold,ax.jk,h.ti,t,y]
  have fm:F x m=false:=by simp [F,fold,ax.mK,h.ti,g.ti,h.bridge]
  have hi:5≤atV F (step x i):=h.fy
  have hj:atV F (step x j)=5:=h.fj
  have hm:atV F (step x m)=4:=q'.dx
  simp only [fi,fj,fm,ft,h.ui,t,g.ti,Bool.false_eq_true,↓reduceIte,
    Bool.toNat_false,Bool.toNat_true] at a b c
  have pay:1≤countBad F k i j m x m:=badM ax st h g od ou q n
  change countBad F k i j m x i=0 ∧ atV F (step x i)=5
  omega

theorem finish (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (g:Site E k j i m (step x m)) (od:Odd E k x)(ou:Odd E k (step x k))
    (q:Info E k i j m x)(q':Info E k j i m (step x m))
    (n:u (R k j i m) E k (step x m)=1):False:=by
  obtain ⟨count,dy⟩:=clearI ax st h g od ou q q' n
  obtain ⟨one,clean⟩:=singleton ax st h q od ou
  let y:=step x i
  let Y:=step y k
  let F:=fold E k
  have row(b:Axis)(hb:b∈R k i j m):(E Y b).toNat+(F Y b).toNat+
      (E x b).toNat+2*(E (step x b) k).toNat≤1+(F y b).toNat:=by
    have eq:F x b=true → E (step x b) k=E (step y b) k:=by
      intro v
      have a:=clearBad i count b hb v
      have t:=away ax h od b hb
      simp [fold,ax.ik,t,commute x b i] at a
      exact a
    have a:=allow ax h od ou b hb
    rw [q.bit] at a
    have c:=rule st h b hb
    have test:∀ X B C u v:Bool,Arm75.allowed true ⟨X,B,C,u,v⟩ →
       (X=true → u=false) → (xor X u=true → u=v) →
       C.toNat+(xor C (!v)).toNat+X.toNat+2*u.toNat≤1+(xor (!X) (!v)).toNat:=by
      unfold Arm75.allowed;decide +kernel
    unfold F Y y
    rw [c.2.2.2.2,c.2.2.1]
    unfold F y at eq
    rw [c.2.1] at eq
    exact test _ _ _ _ _ a (clean b hb) eq
  have z₁:=totalLe _ _ _ row
  simp only [add,scale,const,four ax] at z₁
  change z (R k i j m) E Y+z (R k i j m) F Y+z (R k i j m) E x+
     2*u (R k i j m) E k x≤4+z (R k i j m) F y at z₁
  have z₂:4≤z (R k i j m) E Y+z (R k i j m) F Y:=q.hi
  have z₃:z (R k i j m) F y+2=5:=q.g.trans dy
  rw [one,q.p] at z₁
  omega

theorem impossible (r:Graph)(k i j m:Axis)(x:Nat)(hx:x∈V)(ik:i≠k)(jk:j≠k)(mk:m≠k)
    (ij:i≠j)(im:i≠m)(jm:j≠m)(odd:oddShores r k)
    (h:Site (on r) k i j m x)(h':Site (on r) k j i m (step x m)):False:=by
  have ax:Ax k i j m:=⟨ik,jk,mk,ij,im,jm⟩
  have bx:Ax k j i m:=⟨jk,ik,mk,Ne.symm ij,jm,im⟩
  have o(t:Nat)(ht:t∈V):Odd (on r) k t:=by
    intro a ha b hb ne;exact odd t (List.mem_range.mp ht) a b ne (HM.mp ha) (HM.mp hb)
  have a:=o x hx
  have b:=o _ (small x k hx)
  have c:=o _ (small x m hx)
  have d:=o _ (small _ k (small x m hx))
  have q:=info ax (same r) h h' a b
  have u:=info bx (same r) h' (by rw [twice];exact h) c d
  exact finish ax (same r) h h' a b q u (singleton bx (same r) h' u c d).1
end Terminal276

end

-- phase76/meet/Large76.lean
section

namespace Large76
open Core75 Fold75 Degree75 Edge76 Charges76 Problem76 Problem76.Instance Repair75
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem purchases (p:Instance) (c:p.cut x i) (d:p.cut z j) (n:disjoint x i z j)
    (cx:p.E x p.k=true) (dz:p.E z p.k=true)
    (u:p.buy (slot x j)) (v:p.buy e) : e=slot x j ∨ e=slot z i := by
  by_cases f:e=slot x j
  · exact .inl f
  obtain ⟨_,_,_,_,_,_,t⟩:=Actual76.pair p c d n cx dz v u f
  rcases t with t|t
  · exact .inl t.1
  · exact .inr t.2

theorem absent (p:Instance) (picks:∀ e,p.buy e → e=slot x j ∨ e=slot z i)
    (t:Nat) (h:t∈V) (bi:b≠i) (bj:b≠j) : p.R t b=false := by
  cases v:p.R t b
  · rfl
  have a:p.buy (slot t b) := ⟨good t b h,(get _ t b).trans v⟩
  rcases picks _ a with eq|eq
  · exact (bj (congrArg Prod.fst eq)).elim
  · exact (bi (congrArg Prod.fst eq)).elim

theorem arms (p:Instance) (c:p.cut x i) (nil:p.nils x i=0)
    (picks:∀ e,p.buy e → e=slot x j ∨ e=slot z i)
    (eq:step x m=z) (ij:i≠j) (im:i≠m)
    (bk:b≠p.k) (bi:b≠i) (bj:b≠j) (bm:b≠m) :
    p.E x b≠p.E (step x i) b := by
  intro same
  cases u:p.E x b
  · have a:=Sites75.one axes Sites75.nodup b (Sites75.member b) (p.hole x i)
    change p.hole x i b≤p.nils x i at a
    simp [hole,bk,bi,←same,u,nil] at a
  · have ov:p.overlap x i b:=⟨bi,bk,u,same.symm.trans u⟩
    rcases picks _ (p.buys c ov) with f|f
    · exact bj (tag x i b j _ bi (Ne.symm ij) (p.aimed x i b) (.inl f))
    · rw [←eq] at f
      exact bm (tag x i b m _ bi (Ne.symm im) (p.aimed x i b) (.inr (.inr f)))

theorem disagree (p:Instance) (tight:p.tight) (hx:x∈V)
    (picks:∀ e,p.buy e → e=slot x j ∨ e=slot z i)
    (cx:p.E x p.k=true) (dy:p.E (step x b) p.k=true)
    (bk:b≠p.k) (bi:b≠i) (bj:b≠j) : p.E x b≠p.E (step x p.k) b := by
  obtain ⟨t,s⟩:=p.exactVertical tight b bk x hx
  rw [absent p picks x hx bi bj,absent p picks _ (small _ _ hx) bi bj] at s
  have no : ∀ u v:Bool,twin (true,true,u,v)=0 → solid (true,true,u,v)=0 → u≠v := by
    decide +kernel
  simp only [shape,cx,dy] at t s
  exact no _ _ t s

theorem physical (p:Instance) (c:p.cut x i) (d:p.cut z j) (n:disjoint x i z j)
    (cx:p.E x p.k=true) (dz:p.E z p.k=true) (val:p.a=2)
    (ij:i≠j) (im:i≠m) (jm:j≠m) (mk:m≠p.k) (eq:step x m=z)
    (buyX:p.buy (slot x j)) (buyZ:p.buy (slot z i))
    (h:p.overlap x i j) (v:p.overlap x i m) :
    Terminal276.Site p.E p.k i j m x := by
  obtain ⟨hp,s,_,_⟩:=p.separated c d n
  have picks:∀ e,p.buy e → e=slot x j ∨ e=slot z i :=
    fun _ z => purchases p c d n cx dz buyX z
  have a:=s.1.1
  unfold cross at a
  have ui:p.E (step x i) p.k=false:=by
    cases q:p.E (step x i) p.k
    · rfl
    · simp [cx,q] at a
  have mismatch:=disagree p hp c.1 picks cx (show p.E (step x m) p.k=true by rw [eq,dz])
    mk (Ne.symm im) (Ne.symm jm)
  have upper:p.E (step x p.k) m=false:=by
    cases q:p.E (step x p.k) m
    · rfl
    · exact (mismatch (v.2.2.1.trans q.symm)).elim
  have deg:=Degree276.measured p c d n cx dz val ij im jm mk eq buyX buyZ
  exact {
    ti := cx, ui := ui, no := c.2.2.2, full := p.full hp x c.1 j buyX,
    ly := h.2.2.2, bridge := v.2.2.1, lyM := v.2.2.2, upM := upper,
    arms := fun _ bk bi bj bm => arms p c s.2.1 picks eq ij im bk bi bj bm,
    disagree := fun _ bk bi bj _ dy => disagree p hp c.1 picks cx dy bk bi bj,
    nonempty := fun b _ _ _ _ => (p.exactVertical hp i c.2.1 _ (small x b c.1)).1,
    dx := deg.dx, dy := deg.dy, ux := deg.ux, uy := deg.uy, fx := deg.fx,
    fux := deg.fux, together := deg.together, fy := deg.fy, fuy := deg.fuy,
    dj := deg.dj, fj := deg.fj, normals := deg.normals }

theorem impossible (p:Instance) (c:p.cut x i) (d:p.cut z j) (n:disjoint x i z j)
    (cx:p.E x p.k=true) (dz:p.E z p.k=true) (a:2≤p.a) : False := by
  obtain ⟨val,m,ij,im,jm,mk,eq,bx,bz,ix,mx,jz,mz⟩:=Actual76.form p c d n cx dz a
  have rev:disjoint z j x i :=
    ⟨Ne.symm n.1,Ne.symm n.2.2.1,Ne.symm n.2.1,Ne.symm n.2.2.2⟩
  have back:step z m=x:=by rw [←eq,twice]
  have t:=physical p c d n cx dz val ij im jm mk eq bx bz ix mx
  have u:=physical p d c rev dz cx val (Ne.symm ij) jm im mk back bz bx jz mz
  rw [←eq] at u
  exact Terminal276.impossible p.r p.k i j m x c.1 c.2.1 d.2.1 mk ij im jm p.odd t u

end Large76
end

-- phase76/Layer76.lean
section
namespace Problem76.Instance
open Core75 Fold75 Degree75 Repair75 Edge76 Budget76 Charges76
set_option maxHeartbeats 1000000

def color (k:Axis)(x:Nat):=x.testBit k.val
theorem along (k:Axis)(x:Nat)(i:Axis)(ne:i≠k):color k (step x i)=color k x:=Edge76.stay _ _ _ ne
theorem keyColor (x:Nat)(k i:Axis)(ne:i≠k):color k (slot x i).2=color k x:=by
  cases z:x.testBit i.val <;>simp [slot,z,along _ _ _ ne]
theorem tint (p:Instance)(c:p.cut x i)(t:p.paid x i e):color p.k e.2=color p.k x:=by
  obtain ⟨b,u,y⟩:=t
  have z:=p.aimed x i b
  rw [←y] at z
  rcases z with z|z|z
  · rw [z,keyColor _ _ _ u.2.1]
  · rw [z,keyColor _ _ _ u.2.1,along _ _ _ c.2.1]
  · rw [z,keyColor _ _ _ c.2.1,along _ _ _ u.2.1]

theorem someArm (p:Instance)(n:0<p.arms x i):∃ b,p.overlap x i b:=by
  apply Classical.byContradiction
  intro no
  have e:p.hit x i=(fun _=>0):=by
    funext j;have h:¬p.overlap x i j:=fun t=>no ⟨j,t⟩
    simp [hit,h]
  simp [arms,e,const]at n

theorem shade (p:Instance)(c:p.cut x i)(d:p.cut y j)(n:disjoint x i y j)(pos:0<p.a):
    color p.k x=color p.k y:=by
  obtain ⟨_,u,v,_⟩:=p.separated c d n
  obtain ⟨b,w⟩:=p.someArm (show 0<p.arms x i by rw [u.1.2];exact pos)
  let key:=p.payer x i b
  have t:=p.tint c (show p.paid x i key from ⟨b,w,rfl⟩)
  exact t.symm.trans (p.tint d ((p.pays d).2 v.1.2 key (p.buys c w)))

theorem far (p:Instance)(c:p.cut x i)(d:p.cut y j)(n:disjoint x i y j)(pos:0<p.a)
    (z:Nat)(v:z∈V)(near:color p.k z=color p.k x):normal p.E (step z p.k):=by
  have t:=p.shade c d n pos
  have a:color p.k (step z p.k)≠color p.k x:=by
    change (step z p.k).testBit p.k.val≠_
    rw [bit,←near]
    unfold color;cases z.testBit p.k.val <;>decide
  have m:step z p.k∉four x i y j:=by
    simp only [four,List.mem_cons,List.not_mem_nil,or_false]
    intro e;apply a
    rcases e with e|e|e|e
    · rw [e]
    · rw [e,along _ _ _ c.2.1]
    · rw [e,←t]
    · rw [e,along _ _ _ d.2.1,←t]
  have f:Q p.E=total (four x i y j) (q p.E):=(p.separated c d n).2.2.2
  exact clean p.E _ (nodup n) (p.legal c d) (Nat.le_of_eq f) _ (small _ _ v) m

theorem gap (p:Instance)(u:p.sharp x i)(c:p.E x p.k=true):p.E (step x i) p.k=false:=by
  have z:=u.1
  cases t:p.E (step x i) p.k <;>simp_all [cross]

theorem other (p:Instance)(u:p.detail x i)(a:p.a=1) (b:p.overlap x i j)
    (l:Axis)(lk:l≠p.k)(li:l≠i)(lj:l≠j):p.E x l≠p.E (step x i) l:=by
  have t:=Sites75.one axes Sites75.nodup l (Sites75.member l) (p.hole x i)
  have v:=Sites75.pair axes Sites75.nodup l j (Sites75.member l) (Sites75.member j) lj (p.hit x i)
  change _≤p.nils x i at t
  change _≤p.arms x i at v
  rw [u.2.1]at t
  have h:p.hit x i j=1:=by simp [hit,b]
  rw [h,u.1.2,a]at v
  cases m:p.E x l <;> cases z:p.E (step x i) l <;>simp [hit,hole,overlap,m,z,li,lk]at *

theorem inBuy (p:Instance)(x:Nat)(hx:x∈V)(b:Axis)(on:p.R x b=true):p.buy (slot x b):=
  ⟨good _ _ hx,(get _ _ _).trans on⟩
theorem ground (p:Instance)(w:p.tight)(x:Nat)(hx:x∈V)(b:Axis)
    (on:p.R x b=true):p.E x p.k=true:=by
  have z:=p.paidTT w _ (p.inBuy _ hx b on)
  rw [tt]at z
  exact (Bool.and_eq_true_iff.mp z).1
end Problem76.Instance
end

-- phase76/One76.lean
section
namespace Problem76.Instance
open Core75 Fold75 Degree75 Repair75 Edge76 Charges76
set_option maxHeartbeats 2500000
theorem noSpend (p:Instance)(h:p.tight)(all:Q p.F=0)(v:Nat)(hv:v∈V)
    (l:atV p.E v+atV p.E (step v p.k)≤10)(j:Axis):p.R v j=false:=by
  cases q:p.R v j
  · rfl
  · have t:=p.ground h _ hv _ q
    have z:=p.losses h v hv t
    have m:1≤atV p.R v:=by
      have w:=Sites75.one axes Sites75.nodup j (Sites75.member j) (fun i=>(p.R v i).toNat)
      change (p.R v j).toNat≤atV p.R v at w
      rw [q]at w
      exact w
    have a:=(cleanAll _ all _ hv).1
    have b:=(cleanAll _ all _ (small v p.k hv)).1
    omega

theorem oneImpossible (p:Instance)(c:p.cut x i)(d:p.cut z m)(n:disjoint x i z m)
    (cx:p.E x p.k=true)(a:p.a=1):False:=by
  let y:=step x i
  have hy:y∈V:=small _ _ c.1
  obtain ⟨k,t,_,_⟩:=p.separated c d n
  have cy:p.E y p.k=false:=p.gap t.1 cx
  have all:Q p.F=0:=by
    have f:=p.limit;have u:=k.2
    omega
  have dx:atV p.E x=4 ∧ atV p.E y=4:=by
    have u:=((num p.E x).2.2.1 t.2.2.1).1
    have v:=((num p.E y).2.2.1 t.2.2.2).1
    have s:=p.sumDeg c
    change _+atV p.E y+_= _ at s
    rw [t.2.1,t.1.1,t.1.2,a] at s
    omega
  have nx:=p.far c d n (by omega) _ c.1 rfl
  have ny:=p.far c d n (by omega) _ hy (along _ _ _ c.2.1)
  have budget:atV p.E x+atV p.E (step x p.k)≤10:=by have v:=nx.2;omega
  have fee(j:Axis):p.R x j=false:=p.noSpend k all x c.1 budget j
  have away(j:Axis):p.R (step x p.k) j=false:=
    p.noSpend k all _ (small _ _ c.1) (by rw [twice];omega) j
  have endFee(j:Axis):p.R y j=false:=by
    cases q:p.R y j
    · rfl
    · have f:=p.ground k _ hy _ q
      rw [cy] at f;cases f
  obtain ⟨j,b⟩:=p.someArm (show 0<p.arms x i by rw [t.1.2,a];decide)
  have buy:=p.buys c b
  have dst:=p.aimed x i j
  have w:p.payer x i j=slot (step x j) i:=by
    rcases dst with e|e|e
    · rw [e]at buy
      have f:p.R x j=true:=(get _ _ _).symm.trans buy.2
      rw [fee]at f;cases f
    · rw [e]at buy
      have f:p.R y j=true:=(get _ _ _).symm.trans buy.2
      rw [endFee]at f;cases f
    · exact e
  rw [w]at buy
  have full:=p.full k _ (small _ _ c.1) _ buy
  have disagree (l:Axis)(ne:l≠p.k)(h:p.E (step x l) p.k=true):
      p.E x l≠p.E (step x p.k) l:=by
    have u:=p.exactVertical k l ne x c.1
    rw [fee,away]at u
    simp only [shape,h,cx]at u
    have g:∀a b:Bool,twin (true,true,a,b)=0∧solid (true,true,a,b)=0→a≠b:=by decide +kernel
    exact g _ _ u
  have data:Terminal176.Data p.E p.k i j x:=
    ⟨cx,cy,c.2.2.2,full,b.2.2.1,b.2.2.2,p.other t a b,disagree,
     fun l _ _ _=>(p.exactVertical k i c.2.1 _ (small _ _ c.1)).1,
     dx.1,dx.2,nx.2,ny.1,(cleanAll _ all _ c.1).1,(cleanAll _ all _ hy).1,
     (cleanAll _ all _ (small _ _ c.1)).1,(cleanAll _ all _ (small _ _ hy)).1⟩
  exact Terminal176.impossible _ _ _ _ _ c.1 c.2.1 b.2.1 (Ne.symm b.1) p.odd data
end Problem76.Instance
end

-- phase76/Sharp76.lean
section

namespace Sharp76
open Core75 Fold75 Bound75 Repair75 Edge76 Problem76
open Problem76.Instance (disjoint)
set_option maxRecDepth 7000
set_option maxHeartbeats 2300000

theorem separate (p:Instance)(c:p.cut x i)(d:p.cut y j)(neq:slot x i≠slot y j):
    disjoint x i y j:=by
  have clash (a b:Nat)(cx:p.cut a i)(cy:p.cut b j)(n:slot a i≠slot b j):a≠b:=by
    intro h;subst b
    exact Incident76.impossible p cx cy (fun z=>n (by rw [z]))
  exact ⟨clash _ _ c d neq,clash _ _ c (p.reverse d) (by rwa [ends]),
    clash _ _ (p.reverse c) d (by rwa [ends]),
    clash _ _ (p.reverse c) (p.reverse d) (by rwa [ends,ends])⟩

theorem orient (p:Instance)(c:p.cut x i)(q:p.cross x i=1):
    ∃u,p.cut u i ∧ p.E u p.k=true ∧ slot u i=slot x i:=by
  cases v:p.E x p.k
  · have t:p.E (step x i) p.k=true:=by
      cases e:p.E (step x i) p.k
      · simp [Instance.cross,v,e]at q
      · rfl
    exact ⟨_,p.reverse c,t,ends _ _⟩
  · exact ⟨x,c,v,rfl⟩

theorem impossible (p:Instance):False:=by
  by_cases zero:p.a=0
  · exact Zero76.noPure p.g p.r p.sq p.large p.k p.keep p.odd p.two zero
  obtain ⟨x,i,y,j,c,d,n⟩:=p.twoCuts
  obtain ⟨_,l,r,_⟩:=p.separated c d (separate p c d n)
  obtain ⟨u,a,ut,ua⟩:=orient p c l.1.1
  obtain ⟨v,b,vt,vb⟩:=orient p d r.1.1
  have dis:=separate p a b (by rwa [ua,vb])
  by_cases one:p.a=1
  · exact p.oneImpossible a b dis ut one
  · exact Large76.impossible p a b dis ut vt (by omega)

/-- The crossing edges are unrestricted, but are unchanged during the repair.
    No square-freeness requirement is imposed on the repaired graph. -/
theorem threeDeletions (g r:Graph) (sq:free g) (big:683≤edgeCount g)
    (k:Axis) (keep:agrees g r k) (odd:oddShores r k):3≤delta r g:=by
  have t:=Deletion75.twoDeletions g r sq big k keep odd
  by_cases eq:delta r g=2
  · exact (impossible ⟨g,r,k,sq,big,keep,odd,eq⟩).elim
  · omega

def almost (g:Graph) (k:Axis):=∃r,agrees g r k ∧ oddShores r k ∧ delta r g≤2

theorem sharp (k:Axis) :
    (∀ g,free g → almost g k → edgeCount g≤682) ∧
     ∃ g,free g ∧ almost g k ∧ edgeCount g=682:=by
  constructor
  · rintro g sq ⟨r,keep,odd,few⟩
    by_cases h:683≤edgeCount g
    · have t:=threeDeletions g r sq h k keep odd
      omega
    · omega
  · obtain ⟨g,sq,⟨r,p,t,m⟩,e⟩:=(Repair75.sharp k).2
    exact ⟨g,sq,⟨r,p,t,by omega⟩,e⟩
end Sharp76
end

-- phase78/Triple78.lean
section
namespace Triple78
open Core75 Fold75 Bound75 Repair75 Shared78 BaseTri78
open Refine78 (p)
set_option maxRecDepth 6200
set_option maxHeartbeats 2100000
theorem algebra (u v w:Nat)(a:u≤8)(b:v≤8)(c:w≤8)(cap:require u+require v+require w≤56):
    3*u+v+w<p u+4 ∨ u+3*v+w<p v+4 ∨ u+v+3*w<p w+4:=by
  have f:∀x y z:Fin 9,let u:=x.val;let v:=y.val;let w:=z.val
      require u+require v+require w≤56 →
      3*u+v+w<p u+4 ∨ u+3*v+w<p v+4 ∨ u+v+3*w<p w+4:=by decide +kernel
  exact f ⟨u,by omega⟩ ⟨v,by omega⟩ ⟨w,by omega⟩ cap
theorem outsideOrder (i j k:Axis)(g r:Graph):
    outside j k i g r=outside i j k g r ∧ outside i k j g r=outside i j k g r:=by
  unfold outside;omega
theorem budget (i j k:Axis)(ne:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (u v w:Nat)(a:Link i j k g r s u)(b:Link i k j g r t v)(c:Link j k i g s t w):
    29≤distance g r+distance g s+distance g t:=by
  have r1:=restore i j k ne (Ne.symm ik) (Ne.symm jk) g r
  have s1:=restore i j k ne (Ne.symm ik) (Ne.symm jk) g s
  have t1:=restore i j k ne (Ne.symm ik) (Ne.symm jk) g t
  obtain ⟨u0,u1,u2,u3,u4⟩:=a
  obtain ⟨v0,v1,v2,v3,v4⟩:=b
  obtain ⟨w0,w1,w2,w3,w4⟩:=c
  rw [(outsideOrder i j k g r).2,(outsideOrder i j k g t).2] at v4
  rw [(outsideOrder i j k g s).1,(outsideOrder i j k g t).1] at w4
  by_cases h:29≤distance g r+distance g s+distance g t
  · exact h
  have a:outside i j k g r+2≤u+v:=by omega
  have b:outside i j k g s+2≤u+w:=by omega
  have c:outside i j k g t+2≤v+w:=by omega
  have d:=algebra u v w u0 v0 w0 (by omega)
  omega
def fixes (g r:Graph)(i:Axis):=agrees g r i ∧ oddShores r i
theorem three (g r s t:Graph)(sq:free g)(big:683≤edgeCount g)
    (prior:∀h,allOdd h→15≤distance g h)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)
    (a:fixes g r i)(b:fixes g s j)(c:fixes g t k):
    29≤distance g r+distance g s+distance g t:=by
  have low(x:Graph)(i:Axis)(h:fixes g x i):3≤distance g x:=by
    have z:=Sharp76.threeDeletions g x sq big i h.1 h.2
    unfold distance;omega
  have a0:=low r i a;have b0:=low s j b;have c0:=low t k c
  by_cases h:29≤distance g r+distance g s+distance g t
  · exact h
  obtain ⟨u,hu⟩:=link i j k ij (Ne.symm ik) (Ne.symm jk) g r s sq big prior a.2 b.2 a.1 b.1 (by omega)
  obtain ⟨v,hv⟩:=link i k j ik (Ne.symm ij) jk g r t sq big prior a.2 c.2 a.1 c.1 (by omega)
  obtain ⟨w,hw⟩:=link j k i jk ij ik g s t sq big prior b.2 c.2 b.1 c.1 (by omega)
  exact budget i j k ij ik jk g r s t u v w hu hv hw
end Triple78
end

#print axioms Unique78.close
#print axioms Unique78.unique
#print axioms Twin78.stitch
#print axioms Twin78.pair
#print axioms Twin78.light
#print axioms Triple78.three
