import Std
namespace Excess89
set_option maxHeartbeats 1900000
theorem spectrum (a b c d e f g h:Nat)
    (ab:a≥b)(bc:b≥c)(cd:c≥d)(de:d≥e)(ef:e≥f)(fg:f≥g)(gh:g≥h)
    (lo:h≥13)(s:a+b+c+d+e+f+g+h=114)
    (p:a%2=1∧b%2=1∧c%2=1∧d%2=1∧e%2=1∧f%2=1∧g%2=1∧h%2=1):
    f=13∧g=13∧h=13∧
    ((a=23 ∧ b=13 ∧ c=13 ∧ d=13 ∧ e=13)∨
     (a=21 ∧ b=15 ∧ c=13 ∧ d=13 ∧ e=13)∨
     (a=19 ∧ b=17 ∧ c=13 ∧ d=13 ∧ e=13)∨
     (a=19 ∧ b=15 ∧ c=15 ∧ d=13 ∧ e=13)∨
     (a=17 ∧ b=17 ∧ c=15 ∧ d=13 ∧ e=13)∨
     (a=17 ∧ b=15 ∧ c=15 ∧ d=15 ∧ e=13)∨
     (a=15 ∧ b=15 ∧ c=15 ∧ d=15 ∧ e=15)):=by
  have last:f=13∧g=13∧h=13:=by omega
  refine ⟨last.1,last.2.1,last.2.2,?_⟩
  by_cases five:e>13
  · exact .inr (.inr (.inr (.inr (.inr (.inr (by omega))))))
  by_cases four:d>13
  · exact .inr (.inr (.inr (.inr (.inr (.inl (by omega))))))
  by_cases three:c>13
  · by_cases x:b=15
    · exact .inr (.inr (.inr (.inl (by omega))))
    exact .inr (.inr (.inr (.inr (.inl (by omega)))))
  by_cases two:b>13
  · by_cases x:b=15
    · exact .inr (.inl (by omega))
    exact .inr (.inr (.inl (by omega)))
  exact .inl (by omega)
#print axioms spectrum
end Excess89
