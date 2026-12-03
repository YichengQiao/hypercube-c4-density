import Uniform78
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
#print axioms shores
end Shared78
