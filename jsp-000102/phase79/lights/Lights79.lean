import Std
namespace Lights79
def E (s:Nat) :=
  [0,0,1,2,4,5,7,9,12,13,15,17,20,22,25,28,32,33,35,37,40,42,45,48,
   52,54,57,60,64,67,71,75,80,81,83,85,88,90,93,96,100,102,105,108,
   112,115,119,123,128,130,133,136,140,143,147,151,156,159,163,167,172,
   176,181,186,192][s]?.getD 0
theorem projected (s:Nat)(sz:s≤64)(bd:7*s≤26+2*E s):s≤5 ∧ 5*s+2*E s≤7*s:=by
  have p:∀ x:Fin 65,7*x.val≤26+2*E x.val→x.val≤5 ∧
    5*x.val+2*E x.val≤7*x.val:=by decide +kernel
  exact p ⟨s,by omega⟩ bd

theorem tie (s links touched:Nat)(small:s≤5)(caps:links≤E s)
   (tot:touched≤15)(saving:4+7*s≤2*touched+2*links)
   (shortest:2*touched+2*links≤8*s):
   (s=4 ∧ touched+links=16) ∨ (s=5 ∧ touched=15 ∧ links=5):=by
   have split:s=4∨s=5:=by omega
   rcases split with h|h <;> subst s <;> simp [E] at * <;> omega

theorem sum85 (a b c d e f g h:Nat)
    (sorted:a≤b ∧ b≤c ∧ c≤d ∧ d≤e ∧ e≤f ∧ f≤g ∧ g≤h)
    (triple:30≤a+b+c)(noFour:¬(a=10 ∧ b=10 ∧ c=10 ∧ d=10)):
    85≤a+b+c+d+e+f+g+h:=by omega

-- Three equal tens force three costs of at least twelve.
-- A tied triple, if all other costs are at most eleven,
-- gives a zero pivot and costs at least 15 minus its partner count.
theorem sum86 (a b c d e f g h tc td te:Nat)
    (sorted:a≤b ∧ b≤c ∧ c≤d ∧ d≤e ∧ e≤f ∧ f≤g ∧ g≤h)
    (triple:30≤a+b+c)
    (tens:a=10→b=10→c=10→12≤f)
    (budget:tc+td+te≤a)
    (c0:h≤11→a+b+c=30→15≤tc+c)
    (d0:h≤11→a+b+d=30→15≤td+d)
    (e0:h≤11→a+b+e=30→15≤te+e):
    86≤a+b+c+d+e+f+g+h:=by
    by_cases small:c≤10
    · have ha:a=10:=by omega
      have hb:b=10:=by omega
      have hc:c=10:=by omega
      have p:=tens ha hb hc
      omega
    by_cases low:a+b+c+d+e+f+g+h≤85
    · have z:h≤11:=by omega
      have x:=c0 z (by omega)
      have y:=d0 z (by omega)
      have w:=e0 z (by omega)
      omega
    omega
#print axioms projected
#print axioms tie
#print axioms sum85
#print axioms sum86

theorem light75 (a b c d e f g:Nat)
    (sorted:a≤b ∧ b≤c ∧ c≤d ∧ d≤e ∧ e≤f ∧ f≤g)
    (triple:31≤a+b+c):
    75≤a+b+c+d+e+f+g:=by omega
#print axioms light75
end Lights79
