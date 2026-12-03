import One79
import Pivot79
namespace Large79
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75 Boundary78 Orbit78
set_option maxRecDepth 7000
set_option maxHeartbeats 2500000

theorem endpoint (a b:Nat) (lo:22≤a+b) (hi:a+b≤32):
    (16-Price78.p 5 a)+(16-Price78.p 5 b)≤(a-b)+(b-a):=by
  have table:∀x y:Fin 33,22≤x.val+y.val → x.val+y.val≤32 →
      (16-Price78.p 5 x.val)+(16-Price78.p 5 y.val)≤(x.val-y.val)+(y.val-x.val):=by
    decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ lo hi

abbrev Ledger:=Axis→Nat→Nat
def T (l:List Axis) (w:Ledger) (x:Nat):=total l (fun d=>w d x)
def bill (w:Ledger)(a:Axis):=total V (w a)
def heat (l:List Axis)(w:Ledger)(x:Nat):=walk l (T l w) x
def paid (l:List Axis)(w:Ledger)(a:Axis):= ∃x∈V,
    (32-heat l w x)+(32-heat l w (step x a))≤ bill w a

private theorem localMono (l:List Axis)(f g:Nat→Nat)(p:∀x∈V,f x≤g x)(x:Nat)(hx:x∈V):
    walk l f x≤walk l g x:=by
  induction l generalizing x with
  | nil=>exact p x hx
  | cons d l ih=>exact Nat.add_le_add (ih x hx) (ih _ (small x d hx))

theorem payment (l:List Axis)(w:Ledger)(a:Axis)(f:Nat→Bool)
    (nd:(a::l).Nodup) (five:l.length=5)
    (cover:∀x∈V,∀d∈a::l,(slope f x d).toNat≤w d x)
    (x:Nat)(hx:x∈V) (lo:22≤ct (a::l) f x) (hi:ct (a::l) f x≤32) : paid l w a:=by
  have here(y:Nat)(hy:y∈V):2*Price78.p 5 (ct l f y)≤heat l w y:=by
    have b:=lower l f (by omega) y
    rw [five] at b
    exact Nat.le_trans b (localMono l _ _ (fun x h=>totalLe _ _ _ (fun d hd=>cover x h d (List.mem_cons_of_mem _ hd))) y hy)
  have u:=here x hx
  have v:=here _ (small x a hx)
  have budget:=limited (a::l) nd x hx (fun y=>(slope f y a).toNat)
  rw [walk,symmetric] at budget
  have wbound:total V (fun y=>(slope f y a).toNat)≤bill w a:=
    totalLe _ _ _ (fun y h=>cover y h a (by simp))
  have p:=Boundary78.gap l f a x
  have q:=Boundary78.gap l f a (step x a)
  rw [twice,symmetric] at q
  have p5:=endpoint (ct l f x) (ct l f (step x a)) lo hi
  exact ⟨x,hx,by omega⟩

abbrev Tag:=Bool×Bool×Bool
def tag (i j k:Axis)(x:Nat):Tag:=(x.testBit i.val,x.testBit j.val,x.testBit k.val)
def piece (z:Nat→Tag)(a:Tag)(f:Nat→Nat)(x:Nat):=if z x=a then f x else 0
def weight (z:Nat→Tag)(f:Nat→Nat)(a:Tag):=total V (piece z a f)
theorem region (l:List Axis)(nd:l.Nodup)(z:Nat→Tag)(f:Nat→Nat)
    (constant:∀a∈l,∀x,z (step x a)=z x)(x:Nat)(hx:x∈V):
    walk l f x≤weight z f (z x):=by
  have key (ls:List Axis)(sub:∀a∈ls,a∈l)(y:Nat):walk ls (piece z (z y) f) y=walk ls f y:=by
    induction ls generalizing y with
    | nil=>simp [walk,piece]
    | cons b v ih=>
      have aux:=ih (fun a h=>sub a (List.mem_cons_of_mem _ h))
      have e:=constant b (sub _ (by simp)) y
      have t:=aux (step y b)
      rw [e] at t
      rw [walk,walk,aux,t]
  rw [←key l (fun _ h=>h) x]
  exact limited l nd x hx _

theorem four (z:Nat→Tag)(f:Nat→Nat)(a b c d:Tag)
    (ab:a≠b)(ac:a≠c)(ad:a≠d)(bc:b≠c)(bd:b≠d)(cd:c≠d):
    weight z f a+weight z f b+weight z f c+weight z f d≤total V f:=by
  unfold weight
  rw [←add,←add,←add]
  apply totalLe
  intro y _
  unfold piece
  by_cases A:z y=a
  · simp [A,ab,ac,ad]
  rw [if_neg A]
  by_cases B:z y=b
  · simp [B,bc,bd]
  rw [if_neg B]
  by_cases C:z y=c
  · simp [C,cd]
  rw [if_neg C]
  split <;>omega

theorem full (l:List Axis)(perm:l.Perm axes)(f:Nat→Nat)(x:Nat)(hx:x∈V):
    walk l f x=total V f:=by
  have sz:l.length=8:=perm.length_eq
  have ac(y:Nat)(hy:y∈V):walk l f y=walk l f 0:=by
    induction y using Nat.strongRecOn with
    | ind n ih=>
      rcases descent ⟨n,List.mem_range.mp hy⟩ with e|⟨a,v⟩
      · change n=0 at e;subst n;rfl
      · have z:=invariant l f n a (perm.mem_iff.mpr (Sites75.member a))
        exact z.symm.trans (ih _ v (small _ a hy))
  have q:=totalCong V (walk l f) (fun _=>walk l f 0) ac
  rw [times,sz,const,vLen,ac x hx] at *
  omega

theorem regions (l:List Axis)(w:Ledger)(i j k:Axis)(perm:(i::j::k::l).Perm axes)
    (x:Nat)(hx:x∈V):
    walk [i,j,k] (heat l w) x=total V (T l w):=
  full (i::j::k::l) perm (T l w) x hx

theorem reordering {l m:List Axis}(p:l.Perm m)(f:Axis→Nat):
    total l f=total m f:=by
  induction p with
  | nil=>rfl
  | cons a _ ih=>exact congrArg (fun n=>f a+n) ih
  | swap a b l=>simp [total];omega
  | trans _ _ p q=>exact p.trans q

theorem directions (w:Ledger)(i j k:Axis)(l:List Axis)(perm:(i::j::k::l).Perm axes):
    total V (T l w)+bill w i+bill w j+bill w k=total axes (bill w):=by
  have z:=reordering perm (bill w)
  change bill w i+(bill w j+(bill w k+total l (bill w)))=total axes (bill w) at z
  have q:total V (T l w)=total l (bill w):=swapTotals V l (fun x d=>w d x)
  omega
#print axioms regions
theorem belowHeat (l:List Axis)(w:Ledger)(f:Nat→Bool)
    (cover:∀x∈V,∀d∈l,(slope f x d).toNat≤w d x)(x:Nat)(hx:x∈V):
    bd l f x≤heat l w x:=
  localMono l _ _ (fun x h=>totalLe _ _ _ (cover x h)) x hx

theorem belowLine (l:List Axis)(w:Ledger)(d:Axis)(f:Nat→Bool)
    (cover:∀x∈V,(slope f x d).toNat≤w d x)(x:Nat)(hx:x∈V):
    walk l (fun y=>(slope f y d).toNat) x≤walk l (w d) x:=
  localMono l _ _ cover x hx

theorem splitAxes : ∀i j k:Axis, i≠j → i≠k → j≠k →
    let l:=Pivot79.outside i j k
    (k::l).Perm (common i j) ∧ (j::l).Perm (common i k) ∧
    (i::l).Perm (common j k) ∧ (i::j::k::l).Perm axes:=by
  decide +kernel
#print axioms payment
end Large79
