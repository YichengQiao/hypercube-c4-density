import Bound75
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
