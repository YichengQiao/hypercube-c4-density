import Shared78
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
#print axioms discrepancy
end Shared78
