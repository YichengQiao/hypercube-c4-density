import Std
namespace Gauge78

-- Charge twice the edge contribution to L - 2 (mean gauge distance).
-- t counts the three gauges in which this edge switches.
def cost (n changed t : Int) (edited : Bool) : Int :=
  if edited then 2*(n-changed)-(4-t) else 2*changed-t

theorem common (t:Int)(h:0≤t ∧ t≤2)(b:Bool):
    0≤cost 3 t t b ∧ (t=1 → cost 3 t t b=1) ∧
    (t=0 → cost 3 t t b=0 → b=false) ∧ (t=2 → cost 3 t t b=0 → b=true):=by
  cases b <;> simp [cost] <;> omega

theorem distinguished (t owner sites:Int)(b:Bool)(h:0≤owner ∧ owner≤t)
    (occ:t≤sites ∧ sites≤2):
    -sites≤cost 2 (t-owner) t b ∧
    (sites=1 → t=1 → cost 2 (t-owner) t b = -1 →
      ((owner=1 ∧ b=false) ∨ (owner=0 ∧ b=true))):=by
  cases b <;> simp [cost] <;> omega

def E (s:Nat):Nat:=
  [0,0,1,2,4,5,7,9,12,13,15,17,20,22,25,28,32,33,35,37,40,42,45,48,
   52,54,57,60,64,67,71,75,80][s]?.getD 0

theorem edgeRec (u v:Nat)(h:u+v≤32):
    E u + E v + min u v ≤ E (u+v):=by
  have test : ∀ a b :Fin 33, a.val+b.val≤32 →
       E a.val+E b.val+min a.val b.val≤E (a.val+b.val):=by decide +kernel
  exact test ⟨u,by omega⟩ ⟨v,by omega⟩ h

theorem sixCap (s:Nat)(z:s≤32)(low:6*s≤31+2*E s):
   s≤10 ∧ 3*s+2*E s≤6*s:=by
  have h:∀ x:Fin 33,6*x.val≤31+2*E x.val →
     x.val≤10 ∧ 3*x.val+2*E x.val≤6*x.val:=by decide +kernel
  exact h ⟨s,by omega⟩ low

theorem residual (s L tau E5 E8:Nat)(h:s≤15)(short:L≤32)(bad:L<2*tau)
    (inc:E5≤E8)(maxedges:E8≤E s)
    (price:2*tau+s≤L+E5)(separate:7*s≤L+2*E8):
    s=6 ∨ s=7 ∨ s=8:=by
  have test:∀ u:Fin 16,u.val<E u.val → 7*u.val≤32+2*E u.val →
      u.val=6 ∨ u.val=7 ∨ u.val=8:=by decide +kernel
  have l:s<E s:=by omega
  have b:7*s≤32+2*E s:=by omega
  exact test ⟨s,by omega⟩ l b

theorem equalSix (L tau changed exterior : Int)
    (equality:L+1=2*tau)
    (swaps:0=48-2*(7-changed)-2*(12+2*changed+exterior))
    (full:12+changed+exterior≤tau):33≤L:=by omega

theorem other (s E8 diff L tau : Nat) (size:s=7 ∨ s=8)
    (mx:E8≤E s)(sep:7*s+diff≤L+2*E8)(bad:L<2*tau)
    (colors:E8≤E (s-1)+diff ∨ 48+tau≤2*L):33≤L:=by
  rcases size with h|h <;> subst s <;> simp [E] at * <;>omega
#print axioms common
#print axioms distinguished
#print axioms edgeRec
#print axioms sixCap
#print axioms residual
#print axioms equalSix
#print axioms other
end Gauge78
