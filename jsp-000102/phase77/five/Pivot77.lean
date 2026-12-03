import Five77
import Sharp76
namespace Pivot77
open Core75 Fold75 Degree75 Bound75 Repair75 Edge76 Budget76
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
def label (x:Nat)(z:Nat):Bool:=decide (x=z)
def lab (E:Lab)(k:Axis)(x:Nat):Lab:=fun z i=>
  if i=k then E z i else E z i ^^ label x z ^^ label x (step z i)
def alter (r:Graph)(k:Axis)(x:Nat):Graph:=fun n=>lab (on r) k x (n/8) ⟨n%8,by omega⟩
theorem prop (E:Lab)(st:steady E)(k:Axis)(x:Nat):steady (lab E k x):=by
  intro z i
  unfold lab
  rw [st,twice]
  cases label x z <;>cases label x (step z i) <;>cases E z i <;>rfl
theorem encode (r:Graph)(k:Axis)(x z:Nat)(i:Axis):
    on (alter r k x) z i=lab (on r) k x z i:=by
  have hi:=i.isLt
  have t:addr z i / 8=min z (step z i):=by unfold addr;omega
  have v:(⟨addr z i %8,by omega⟩:Axis)=i:=by apply Fin.ext;unfold addr;dsimp;omega
  change lab (on r) k x (addr z i /8) ⟨addr z i%8,_⟩=_
  rw [t,v]
  by_cases p:z≤step z i
  · rw [Nat.min_eq_left p]
  · rw [Nat.min_eq_right (by omega)];exact prop _ (same r) k x z i

theorem keep (r:Graph)(k:Axis)(x z:Nat):on (alter r k x) z k=on r z k:=by
  simp [encode,lab]

theorem odd (r:Graph)(k:Axis)(x:Nat)(o:oddShores r k):oddShores (alter r k x) k:=by
  intro z hz i j ij ik jk
  have h:∀a b c d p q u v:Bool,
    even (a ^^ p ^^ q,b ^^ u ^^ v,c ^^ p ^^ u,d ^^ q ^^ v)=even (a,b,c,d):=by decide +kernel
  simp only [shape,encode,lab,if_neg ik,if_neg jk,commute z j i,h]
  exact o z hz i j ij ik jk

def localize (x:Nat)(f:Key→Nat)(e:Key):=if e=slot x e.1 then f e else 0
theorem loc (x:Nat)(hx:x∈V)(f:Key→Nat):sum (localize x f)=total axes (fun i=>f (slot x i)):=by
  apply totalCong;intro i _
  have h: (slot x i).2∈lower i:=good x i hx
  change total (lower i) (fun z=>if (i,z)=slot x i then f (i,z) else 0)=_
  have q(z:Nat):((i,z)=slot x i)=(z=(slot x i).2):=by simp [slot]
  simp only [q]
  rw [pick (lower i) (List.nodup_range.filter _) _ (fun z=>f (i,z)),if_pos h]
  rfl

def carry (g r:Graph)(k:Axis)(e:Key):=if e.1=k then 0 else (value g e && value r e).toNat
theorem pivot (g r:Graph)(k:Axis)(x:Nat)(hx:x∈V)(hp:agrees g r k):
    delta (alter r k x) g+sum (localize x (w (extras r g)))=
    delta r g+sum (localize x (carry g r k)):=by
  change sum (w _)+_=sum (w _)+_
  rw [←Edge76.plus,←Edge76.plus]
  apply Edge76.eq;intro e he
  have toggle(i:Axis)(ne:i≠k):on (alter r k x) x i=(!on r x i):=by
    simp [encode,lab,label,ne,Sites75.stepNe]
  by_cases check:e=slot x e.1
  · simp only [localize,if_pos check]
    rw [check]
    let i:=e.1
    change w (extras (alter r k x) g) (slot x i)+w (extras r g) (slot x i)=
      w (extras r g) (slot x i)+carry g r k (slot x i)
    simp only [w,carry,get,extra,show (slot x i).1=i from rfl]
    by_cases t:i=k
    · simp [t,keep,hp x hx]
    · simp [t,toggle i t,Nat.add_comm]
  simp only [localize,if_neg check,Nat.add_zero]
  have n:x≠e.2:=by intro l;apply check;rw [l,home e he]
  have m:x≠step e.2 e.1:=by intro l;apply check;rw [l,ends,home e he]
  simp [w,value,extra,encode,lab,label,n,m]

theorem spent (p:Payers77.Instance)(x:Nat)(hx:x∈V):
    atV (on (extras p.r p.g)) x+atV (on (extras p.g p.r)) x+(p.E x p.k).toNat≤atV p.E x:=by
  have c:=pivot p.g p.r p.k x hx p.keep
  have h:agrees p.g (alter p.r p.k x) p.k:=by
    intro t ht;exact (keep p.r p.k x t).trans (p.keep t ht)
  have t:=Sharp76.threeDeletions p.g (alter p.r p.k x) p.sq p.large p.k h (odd p.r p.k x p.odd)
  rw [p.three,loc _ hx,loc _ hx]at c
  simp only [w,get] at c
  change delta _ _+atV (on (extras p.r p.g)) x=_ at c
  have n(i:Axis):carry p.g p.r p.k (slot x i)+(on (extras p.g p.r) x i).toNat+
      (if i=p.k then (p.E x i).toNat else 0)=(p.E x i).toNat:=by
    simp only [carry,show (slot x i).1=i from rfl,get,extra,Payers77.Instance.E]
    by_cases ak:i=p.k
    · simp [ak,p.keep x hx]
    simp only [if_neg ak];cases on p.g x i <;>cases on p.r x i <;>rfl
  have z:=totalCong axes _ _ (fun i _=>n i)
  rw [add,add,pick axes Sites75.nodup,if_pos (Sites75.member _)] at z
  change _+atV (on (extras p.g p.r)) x+(p.E x p.k).toNat=atV p.E x at z
  omega
#print axioms spent
end Pivot77

