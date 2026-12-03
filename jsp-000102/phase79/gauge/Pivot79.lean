import Stitch78
import Parity78

namespace Pivot79
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
open PairBase78 (half)
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

abbrev Mark := Nat → Bool
def meet (f g:Mark) : Mark := fun x=> f x && g x
def outside (i j k:Axis) := axes.filter fun a => a≠i ∧ a≠j ∧ a≠k

private theorem double (f:Nat→Nat)(i:Axis)(h:∀x∈V,f (step x i)=f x):
    total V f=2*total V (half f i):=by
  have key(x:Nat)(hx:x∈V):f x=half f i x+half f i (step x i):=by
    simp only [half,Edge76.bit,h x hx]
    cases x.testBit i.val <;>simp
  have w:=totalCong V _ _ key
  rw [add,repeatSum (half f i) i] at w
  omega

theorem orbitMass (L:List Axis) (nd:L.Nodup) (f:Nat→Nat)
    (inv:∀a∈L,∀x∈V,f (step x a)=f x):
    ∃w,total V f=2^L.length*w:=by
  induction L generalizing f with
  | nil => exact ⟨total V f,by simp⟩
  | cons k l ih =>
    have v:=double f k (inv k (by simp))
    obtain ⟨w,u⟩:=ih (List.nodup_cons.mp nd).2 (half f k) (by
      intro a ha x hx
      have neq:a≠k:= by intro eq;subst a;exact (List.nodup_cons.mp nd).1 ha
      simp only [half,Edge76.stay x a k neq,inv a (by simp [ha]) x hx])
    refine ⟨w,?_⟩
    rw [v,u,List.length_cons,Nat.pow_succ,Nat.mul_comm (2^l.length) 2,Nat.mul_assoc]

private theorem five : ∀i j k:Axis,i≠j → i≠k → j≠k → (outside i j k).length=5:=by
  decide +kernel

def synchronized (f g h : Mark) := ∀x∈V, ((f x ^^ g x) ^^ h x)=false

theorem synchronize (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (r s t:Graph) (f g h:Mark)
    (a:potential i j (diff r s) f) (b:potential i k (diff r t) g)
    (c:potential j k (diff s t) h)
    (u:volume f≤10) (v:volume g≤10) (w:volume h≤10) :
    synchronized f g h := by
  let n:Mark:= fun x=>(f x ^^ g x) ^^ h x
  have inv:∀d∈outside i j k,∀x∈V,n (step x d)=n x:=by
    intro d hd x hx
    have dd:d≠i ∧ d≠j ∧ d≠k:=by simpa [outside,Sites75.member] using hd
    have A:=a x hx d ((memCommon _ _ _).mpr ⟨dd.1,dd.2.1⟩)
    have B:=b x hx d ((memCommon _ _ _).mpr ⟨dd.1,dd.2.2⟩)
    have C:=c x hx d ((memCommon _ _ _).mpr dd.2)
    unfold diff slope at A B C
    have key: ∀p q r f g h F G H:Bool,
      (p ^^ q)=(f ^^ F) → (p ^^ r)=(g ^^ G) → (q ^^ r)=(h ^^ H) →
      ((F ^^ G) ^^ H)=((f ^^ g) ^^ h):=by decide +kernel
    exact key _ _ _ _ _ _ _ _ _ A B C
  obtain ⟨m,hm⟩:=orbitMass (outside i j k) (Sites75.nodup.filter _) (fun x=>(n x).toNat)
    (fun d hd x hx => congrArg Bool.toNat (inv d hd x hx))
  rw [five i j k ij ik jk] at hm
  change volume n=32*m at hm
  have le:volume n≤volume f +volume g+volume h:=by
    unfold volume
    rw [←add,←add]
    apply totalLe
    intro x _
    unfold n
    cases f x <;> cases g x <;> cases h x <;>decide
  have z:volume n=0:=by omega
  intro x hx
  have lower (l:List Nat) (m:Nat) (a:m∈l):m≤l.sum:=by
    induction l with
    | nil=>simp at a
    | cons y l ih=>
      rw [List.sum_cons]
      rcases List.mem_cons.mp a with a|a
      · omega
      · have r:=ih a
        omega
  have ll: (n x).toNat≤volume n:=lower _ _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  change n x=false
  cases nn:n x
  · rfl
  · simp [nn,z] at ll
def switch (r:Graph) (f:Mark) :Graph := fun n=>
  let a:Axis:= ⟨n%8,by omega⟩
  on r (n/8) a ^^ slope f (n/8) a

theorem onSwitch (r:Graph) (f:Mark) (x:Nat) (a:Axis) :
    on (switch r f) x a=(on r x a ^^ slope f x a):=by
  have m:=a.isLt
  have t:addr x a / 8=min x (step x a):=by unfold addr;omega
  have u:(⟨addr x a %8,by omega⟩:Axis)=a:=by apply Fin.ext;unfold addr;dsimp;omega
  change (on r (addr x a/8) ⟨addr x a%8,_⟩ ^^ slope f (addr x a/8) ⟨addr x a%8,_⟩)=_
  rw [t,u]
  by_cases p:x≤step x a
  · rw [Nat.min_eq_left p]
  · rw [Nat.min_eq_right (by omega),same]
    simp only [slope,twice,Bool.xor_comm]

theorem switchSquare (r:Graph) (f:Mark) (x:Nat) (a b:Axis) :
    even (shape (on (switch r f)) a b x)=even (shape (on r) a b x):=by
  have p:∀a b c d x y u v:Bool,
    even (a ^^ (x ^^ y),b ^^ (u ^^ v),c ^^ (x ^^ u),d ^^ (y ^^ v))=
    even (a,b,c,d):=by decide +kernel
  simp only [shape,onSwitch,slope,commute x b a,p]

theorem oddSwitch (r:Graph) (f:Mark) (o:allOdd r) : allOdd (switch r f):=by
  intro x hx a b n
  rw [switchSquare]
  exact o x hx a b n

theorem switchShore (r:Graph) (f:Mark) (i:Axis) (o:oddShores r i) :
    oddShores (switch r f) i:=by
  intro x hx a b n u v
  rw [switchSquare]
  exact o x hx a b n u v

def colors (f g h u v w:Mark):=∀ x∈V,
  (u x && v x)=false ∧ (u x && w x)=false ∧ (v x && w x)=false ∧
  f x=(u x ^^ v x) ∧ g x=(u x ^^ w x) ∧ h x=(v x ^^ w x)

theorem color (f g h:Mark) (z:synchronized f g h) :
    colors f g h (meet f g) (meet f h) (meet g h):=by
  intro x hx
  have key:=z x hx
  unfold meet
  cases a:f x <;>cases b:g x <;>cases c:h x <;>simp [a,b,c] at *

def fit (H r:Graph) (i:Axis) (u:Mark):=
  ∀x∈V,∀a:Axis,a≠i→ on H x a=(on r x a ^^ slope u x a)

theorem fitOdd (H r:Graph) (i:Axis) (u:Mark) (q:fit H r i u) (o:oddShores r i) :
    oddShores H i:=by
  intro x hx a b n ai bi
  have vx:x∈V:=List.mem_range.mpr hx
  have p:=switchShore r u i o x hx a b n ai bi
  simp only [shape,onSwitch] at p
  simp only [shape,q x vx a ai,q _ (small x b vx) a ai,q x vx b bi,q _ (small x a vx) b bi]
  exact p

theorem agree (r s:Graph) (i j:Axis) (f u v:Mark) (z:potential i j (diff r s) f)
    (eq:∀x∈V,f x=(u x ^^ v x)) (x:Nat) (hx:x∈V) (a:Axis) (ai:a≠i) (aj:a≠j):
    on (switch r u) x a = on (switch s v) x a:=by
  have e:=z x hx a ((memCommon i j a).mpr ⟨ai,aj⟩)
  simp only [diff,slope,eq x hx,eq _ (small x a hx)] at e
  simp only [onSwitch,slope]
  have key:∀r s u v U W:Bool, (r ^^ s)=((u ^^ v) ^^ (U ^^ W)) →
     (r ^^ (u ^^ U))=(s ^^ (v ^^ W)):=by decide +kernel
  exact key _ _ _ _ _ _ e

theorem assemble (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (r s t:Graph) (f g h u v w:Mark)
    (a:potential i j (diff r s) f) (b:potential i k (diff r t) g)
    (c:potential j k (diff s t) h) (z:colors f g h u v w)
    (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k) :
    ∃H,allOdd H ∧ fit H r i u ∧ fit H s j v ∧ fit H t k w :=by
  let H:=stitch (switch r u) (switch s v) j (fun _=>false)
  have e(x:Nat)(d:Axis):on H x d=if d=j then on (switch r u) x d else on (switch s v) x d:=by
    simp [H,stitched,joined,slope]
  have R:fit H r i u:=by
    intro x hx d di
    rw [e,←onSwitch]
    by_cases dj:d=j
    · rw [if_pos dj]
    · rw [if_neg dj]
      exact (agree r s i j f u v a (fun x h=>(z x h).2.2.2.1) x hx d di dj).symm
  have S:fit H s j v:=by
    intro x _ d dj
    rw [e,if_neg dj,onSwitch]
  have T:fit H t k w:=by
    intro x hx d dk
    rw [e,←onSwitch]
    by_cases dj:d=j
    · rw [if_pos dj]
      exact agree r t i k g u w b (fun x h=>(z x h).2.2.2.2.1) x hx d (dj ▸ Ne.symm ij) dk
    · rw [if_neg dj]
      exact agree s t j k h v w c (fun x h=>(z x h).2.2.2.2.2) x hx d dj dk
  refine ⟨H,?_,R,S,T⟩
  intro x hx d l dl
  have vx:x<256:=List.mem_range.mp hx
  by_cases hi:d≠i ∧ l≠i
  · exact fitOdd _ _ _ _ R ro x vx d l dl hi.1 hi.2
  by_cases hj:d≠j ∧ l≠j
  · exact fitOdd _ _ _ _ S so x vx d l dl hj.1 hj.2
  have dk:d≠k:=by
    intro q
    have li:l=i:=Classical.byContradiction (fun ne=>hi ⟨q ▸ Ne.symm ik,ne⟩)
    exact hj ⟨q ▸ Ne.symm jk,li ▸ ij⟩
  have lk:l≠k:=by
    intro q
    have di:d=i:=Classical.byContradiction (fun ne=>hi ⟨ne,q ▸ Ne.symm ik⟩)
    exact hj ⟨di ▸ ij,q ▸ Ne.symm jk⟩
  exact fitOdd _ _ _ _ T to' x vx d l dl dk lk

theorem gauge (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (r s t:Graph) (f g h:Mark)
    (a:potential i j (diff r s) f) (b:potential i k (diff r t) g)
    (c:potential j k (diff s t) h)
    (u:volume f≤10) (v:volume g≤10) (w:volume h≤10)
    (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k) :
    colors f g h (meet f g) (meet f h) (meet g h) ∧
    ∃H,allOdd H ∧ fit H r i (meet f g) ∧ fit H s j (meet f h) ∧ fit H t k (meet g h) :=by
  have d:=color f g h (synchronize i j k ij ik jk r s t f g h a b c u v w)
  exact ⟨d,assemble i j k ij ik jk r s t f g h _ _ _ a b c d ro so to'⟩
#print axioms gauge
#print axioms synchronize
#print axioms oddSwitch
end Pivot79
