import Anchor81
namespace Copy81
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81
open Charge79 (D)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def pack (E:Lab):Graph:=fun n=>E (n/8) ⟨n%8,by omega⟩
theorem unpack (E:Lab)(s:steady E):on (pack E)=E:=by
  funext x a
  have m:=a.isLt
  have t:addr x a/8=min x (step x a):=by unfold addr;omega
  have u:(⟨addr x a %8,by omega⟩:Axis)=a:=by apply Fin.ext;unfold addr;dsimp;omega
  change E (addr x a/8) ⟨addr x a%8,_⟩=_
  rw [t,u]
  by_cases p:x≤step x a
  · rw [Nat.min_eq_left p]
  rw [Nat.min_eq_right (by omega),s]

def layer (g H:Graph)(i:Axis):Lab:=fun x a=>if a=i then on g x a else on H x a
def lift (g H:Graph)(i:Axis)(s:Bool):Lab:=fun x a=>
  if x.testBit i.val=s then layer g H i x a else fold (layer g H i) i (step x i) a
def fixed (H:Graph)(i:Axis)(s:Bool):=∀x∈V,x.testBit i.val=s→∀a b:Axis,
   a≠b→a≠i→b≠i→even (shape (on H) a b x)=false
def copy (g H:Graph)(i:Axis)(s:Bool):=pack (lift g H i s)

theorem vertical (g H:Graph)(i:Axis)(s:Bool)(x:Nat):lift g H i s x i=on g x i:=by
  simp [lift,layer,fold,same]
theorem steadyLift (g H:Graph)(i:Axis)(s:Bool):steady (lift g H i s):=by
  have e:steady (layer g H i):=by intro x a;simp [layer,same]
  have f:=stay _ e i
  intro x a
  by_cases h:a=i
  · subst a;rw [vertical,vertical,same]
  unfold lift
  rw [Edge76.stay x a i h,commute x a i,e,f]

theorem horizontal (g H:Graph)(i:Axis)(s:Bool)(ok:fixed H i s)(x:Nat)(hx:x∈V)
    (a b:Axis)(ne:a≠b)(ai:a≠i)(bi:b≠i):
    even (shape (lift g H i s) a b x)=false:=by
  have r(t:Nat):shape (layer g H i) a b t=shape (on H) a b t:=by simp [shape,layer,ai,bi]
  by_cases side:x.testBit i.val=s
  · have h:shape (lift g H i s) a b x=shape (layer g H i) a b x:=by
      simp only [shape,lift,Edge76.stay x a i ai,Edge76.stay x b i bi,if_pos side]
    rw [h,r];exact ok x hx side a b ne ai bi
  have h:shape (lift g H i s) a b x=shape (fold (layer g H i) i) a b (step x i):=by
    simp only [shape,lift,Edge76.stay x a i ai,Edge76.stay x b i bi,if_neg side,commute x a i,commute x b i]
  rw [h,Bound75.parity _ _ _ _ ai bi,r]
  apply ok _ (Core75.small _ _ hx) _ a b ne ai bi
  rw [Edge76.bit]
  cases t:x.testBit i.val <;> cases s <;>simp_all

theorem across (g H:Graph)(i a:Axis)(s:Bool)(x:Nat)(ai:a≠i):
    even (shape (lift g H i s) i a x)=false:=by
  unfold shape;rw [vertical,vertical]
  have t:∀u v w:Bool,even (u,v,w,if u=v then !w else w)=false ∧
     even (u,v,(if u=v then !w else w),w)=false:=by decide +kernel
  have r:∀b c:Bool, (!b)=c ↔ b≠c:=by decide +kernel
  simp only [lift,Edge76.bit,r,twice,fold,layer,if_neg ai,↓reduceIte,same,commute x i a]
  by_cases side:x.testBit i.val=s
  · simp only [if_pos side,if_neg (show ¬x.testBit i.val≠s from fun f=>f side)]
    exact (t _ _ _).1
  simp only [if_neg side,if_pos side]
  exact (t _ _ _).2

theorem odd (g H:Graph)(i:Axis)(s:Bool)(ok:fixed H i s):allOdd (copy g H i s):=by
  intro x hx a b ne
  unfold copy;rw [unpack _ (steadyLift _ _ _ _)]
  by_cases h:a=i
  · subst a;exact across _ _ _ _ _ _ (Ne.symm ne)
  by_cases k:b=i
  · subst b
    have v:∀u v w z:Bool,even (u,v,w,z)=even (w,z,u,v):=by decide +kernel
    unfold shape;rw [v]; exact across g H i a s x h
  exact horizontal _ _ _ _ ok _ hx _ _ ne h k
#print axioms odd
end Copy81
