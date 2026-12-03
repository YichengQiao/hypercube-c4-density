import Type83
namespace Loss83
open Core75 Fold75 Degree75 PairBase78 Slot79 Bound75 Shared78 Defect80 Star81
open Pivot79 (switch onSwitch oddSwitch)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5700

def bounded (g H:Graph)(n:Nat):=∀a x, x∈V→diff g H x a=true→incident g a x≤n
def positive (g:Graph):=∀H,nearest g H→bounded g H 6
def chosen (g H:Graph)(a:Axis)(x:Nat):=
  if diff g H x a && decide (4≤incident g a x) then 1 else 0
def many (g H:Graph):=total axes fun a=>total (Edge76.lower a) (chosen g H a)

theorem doubleCount (g H:Graph):Charge79.sum (chosen g H)=2*many g H:=by
  have h(a:Axis)(x:Nat):incident g a (step x a)=incident g a x:=by
    apply totalCong
    intro b _
    rw [Defect80.swap g a b,Defect80.move,Defect80.swap g b a]
  unfold many Charge79.sum
  rw [←scale]
  apply totalCong
  intro a _
  unfold Edge76.lower
  rw [filtered]
  exact double _ a (by intro x;simp [chosen,diff,same,h])

theorem load (g H:Graph)(o:allOdd H)(n:Nat)(c:bounded g H (3+n)):
    scaled g≤8*(3*distance g H+n*many g H):=by
  have t(a:Axis)(x:Nat)(hx:x∈V):
    (if diff g H x a then incident g a x else 0) ≤
       3*Charge79.D g H a x+n*chosen g H a x:=by
    unfold chosen Charge79.D
    cases b:diff g H x a
    · simp
    have u:=c a x hx b
    by_cases p:4≤incident g a x <;>simp [p] <;>omega
  have p:=Charge79.le _ _ t
  rw [Charge79.plus,Charge79.times,Charge79.times,Charge79.totalD,doubleCount]at p
  have q:=count g H o
  have eq:n*(2*many g H)=2*(n*many g H):=by rw [Nat.mul_left_comm]
  rw [eq]at p
  omega

theorem four (g H:Graph)(p:positive g)(o:nearest g H)
    (d:scaled g=440)(t:distance g H=15):4≤many g H:=by
  have h:=load g H o.1 3 (p H o)
  omega

theorem tied (g H:Graph)(p:positive g)(o:nearest g H)
    (s:Nat→Bool)(tie:distance g (switch H s)=distance g H)
    (a:Axis)(x:Nat)(hx:x∈V)(cut:s x≠s (step x a)):
    incident g a x≤6:=by
  have n:nearest g (switch H s):=⟨oddSwitch H s o.1,fun K v=>by rw [tie];exact o.2 K v⟩
  have e:diff g H x a=true ∨ diff g (switch H s) x a=true:=by
    unfold diff
    rw [onSwitch]
    have test:∀b c v w:Bool,v≠w → (b^^c)=true ∨ (b^^(c^^(v^^w)))=true:=by decide +kernel
    exact test _ _ _ _ cut
  cases e with
  | inl e=>exact p _ o a x hx e
  | inr e=>exact p _ n a x hx e
#print axioms load
#print axioms four
#print axioms tied
end Loss83
