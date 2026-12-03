import Fold75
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
