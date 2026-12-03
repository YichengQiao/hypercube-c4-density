import Layers85
import Masks86
namespace Groups86
open Masks86
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
def tests (g:Group):Bool:=
   g.2.all (fun m=>(m.2 &&& g.1)==g.1) &&
   (List.finRange 4).all (fun c=>g.2.any (fun m=>(g.1 &&& mask c)==(m.2 &&& mask c)))
theorem alignment : groups.all tests = true := by decide +kernel
def ids:=groups.flatMap fun g=>g.2.map Prod.fst
theorem covered : ids.Nodup ∧ ids.length=77 ∧ ∀i:Fin 77,i.val∈ids:=by decide +kernel
def loc (c:Fin 4)(t:Fin 80):=128+4*t.val+c.val
theorem membership : ∀c:Fin 4,∀t:Fin 80,(mask c).testBit (loc c t)=true:=by decide +kernel

theorem inclusion (g:Group)(hg:g∈groups)(m:Nat×Nat)(hm:m∈g.2)(k:Nat)
    (yes:g.1.testBit k=true):m.2.testBit k=true:=by
  have t:=List.all_eq_true.mp alignment g hg
  have h:=(Bool.and_eq_true_iff.mp t).1
  have p:=eq_of_beq (List.all_eq_true.mp h m hm)
  have h:=congrArg (fun v:Nat=>v.testBit k) p
  simpa only [Nat.testBit_and,yes,Bool.and_true] using h

def cell (word:Nat)(c:Fin 4)(t:Fin 80):=word.testBit (loc c t)
theorem chamber (g:Group)(hg:g∈groups)(c:Fin 4):
    ∃m∈g.2,cell g.1 c=cell m.2 c:=by
  have t:=List.all_eq_true.mp alignment g hg
  have h:=(Bool.and_eq_true_iff.mp t).2
  have j:∀i:Fin 4,i∈List.finRange 4:=by decide +kernel
  obtain ⟨m,hm,e⟩:=List.any_eq_true.mp (List.all_eq_true.mp h c (j c))
  refine ⟨m,hm,?_⟩
  funext u
  have s:=congrArg (fun v:Nat=>v.testBit (loc c u)) (eq_of_beq e)
  simpa only [cell,Nat.testBit_and,membership,Bool.and_true] using s
open Core75
def slice (x i:Nat):=x%2^i+(x/2^(i+1))*2^i
def withFar (rest:Graph)(m:Nat):Graph:=fun e=>
  let d:=e%8
  let x:=e/8
  if x≥128 ∧ d≠7 then m.testBit (64*d+slice (x%128) d) else rest e
def lower (d:Fin 7)(k:Fin 64):=k.val%2^d.val + (k.val/2^d.val)*2^(d.val+1)
def emb (d:Fin 7):Axis:=⟨d.val,by omega⟩
theorem slots:∀ d:Fin 7,∀k:Fin 64,
    let e:=addr (128+lower d k) (emb d)
    e%8=d.val ∧ e/8≥128 ∧ slice (e/8%128) (e%8)=k.val:=by decide +kernel
theorem physical (rest:Graph)(m:Nat)(d:Fin 7)(k:Fin 64):
    on (withFar rest m) (128+lower d k) (emb d)=m.testBit (64*d.val+k.val):=by
  obtain ⟨a,b,c⟩:=slots d k
  unfold on withFar;dsimp only
  rw [if_pos ⟨b,by omega⟩,c,a]
def channel (t:Fin 80):Fin 7:=⟨2+t.val/16,by omega⟩
def internalSite (c:Fin 4)(t:Fin 80):Fin 64:=⟨4*(t.val%16)+c.val,by omega⟩
theorem physicalChamber (rest:Graph)(m:Nat)(c:Fin 4)(t:Fin 80):
    let d:=channel t
    let k:=internalSite c t
    lower d k%4=c.val ∧
     on (withFar rest m) (128+lower d k) (emb d)=cell m c t:=by
  have test:∀u:Fin 4,∀v:Fin 80,lower (channel v) (internalSite u v)%4=u.val ∧
       64*(channel v).val+(internalSite u v).val=loc u v:=by decide +kernel
  obtain ⟨a,b⟩:=test c t
  dsimp only
  refine ⟨a,?_⟩
  rw [physical,b];rfl
def codes (g:Graph)(m:Nat):=∀d:Fin 7,∀k:Fin 64,
   on g (128+lower d k) (emb d)=m.testBit (64*d.val+k.val)
def toDir (d:Axis):Fin 7:=⟨d.val%7,by omega⟩
def toSlot (e:Nat):Fin 64:=⟨slice (e/8%128) (e%8)%64,by omega⟩
theorem reverse:∀x:Fin 256,∀d:Axis,
    let e:=addr x d
    e/8≥128 ∧ e%8≠7 → e=addr (128+lower (toDir d) (toSlot e)) (emb (toDir d)):=by decide +kernel
theorem reconstruct (g:Graph)(m:Nat)(h:codes g m)(x:Nat)(hx:x<256)(d:Axis):
    on (withFar g m) x d=on g x d:=by
  by_cases e:(addr x d)/8≥128 ∧ (addr x d)%8≠7
  · let a:=toDir d
    let k:=toSlot (addr x d)
    have t:addr x d=addr (128+lower a k) (emb a):=reverse ⟨x,hx⟩ d e
    unfold on;rw [t];exact (physical g m a k).trans (h a k).symm
  unfold on withFar;dsimp only;rw [if_neg e]
#print axioms reconstruct
#print axioms physicalChamber
theorem project (g:Group)(hg:g∈groups)(m:Nat×Nat)(hm:m∈g.2)(rest:Graph)
    (ok:free (withFar rest m.2)):free (withFar rest g.1):=by
  have keep(e:Nat):withFar rest g.1 e=true→withFar rest m.2 e=true:=by
    unfold withFar;dsimp only;split
    · exact inclusion _ hg m hm _
    · exact id
  intro x hx a b n u
  exact ok x hx a b n ⟨keep _ u.1,keep _ u.2.1,keep _ u.2.2.1,keep _ u.2.2.2⟩
theorem cheap (g:Group)(hg:g∈groups)(c:Fin 4)
    (cost:(Fin 80→Bool)→Nat)(bound:Nat)
    (valid:∀m∈g.2,bound≤cost (cell m.2 c)):bound≤cost (cell g.1 c):=by
  obtain ⟨m,h,u⟩:=chamber _ hg c
  rw [u];exact valid m h
theorem exclusion (g:Group)(hg:g∈groups)(admissible:Nat→Graph→Prop)
    (no:∀rest,(∃m∈g.2,admissible m.1 rest)→¬free (withFar rest g.1)):
    ∀m∈g.2,∀rest,admissible m.1 rest→¬free (withFar rest m.2):=by
  intro m hm rest h ok
  exact no rest ⟨m,hm,h⟩ (project _ hg _ hm rest ok)
theorem actual (G:Graph)(g:Group)(hg:g∈groups)(m:Nat×Nat)(hm:m∈g.2)
    (h:codes G m.2)(ok:free G):free (withFar G g.1):=by
  apply project g hg m hm
  intro x hx a b n u
  have t:∀x:Fin 256,∀i:Axis,step x i<256:=by decide +kernel
  rw [reconstruct _ _ h x hx,reconstruct _ _ h x hx,
      reconstruct _ _ h _ (t ⟨x,hx⟩ a),reconstruct _ _ h _ (t ⟨x,hx⟩ b)]at u
  exact ok x hx a b n u
#print axioms actual
#print axioms cheap
#print axioms project
#print axioms exclusion
#print axioms alignment
#print axioms covered
#print axioms inclusion
#print axioms chamber
end Groups86
