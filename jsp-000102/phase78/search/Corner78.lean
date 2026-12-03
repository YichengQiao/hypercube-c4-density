import Std
namespace Corner78

def q(d:Int):Int:=(d-5)*(d-6)/2
def gap(d o A:Int):Int:=30*A+160*q d-(20+21*(4-d))*o

theorem localSlack (d o c A:Int)(d0:0≤d)(d8:d≤8)
  (po:0≤o)(oc:o≤c)(cn:c≤d*(8-d))(a0:0≤A)(al:c-2*(8-d)≤A):
    o≤gap d o A ∨ (d=4 ∧ o=8 ∧ c=8 ∧ A=0):=by
  have sp:d=0∨d=1∨d=2∨d=3∨d=4∨d=5∨d=6∨d=7∨d=8:=by omega
  rcases sp with h|h|h|h|h|h|h|h|h <;> subst d <;>simp [gap,q] at * <;>omega

theorem globalSlack (Q Z O C A R G M:Int)(q0:0≤Q)(o0:0≤O)(a0:0≤A)
    (ledger:Q=Z-O-1)(identity:R=16*Z-4*O+A-8*Q)
    (simple:R≤6*C+12*O)(price:30*(R-A)≤180*C+280*O+160*Q-G)
    (paid:M≤G)(neigh:4*O≤17*M):
    3*C≥4*Q+8 ∧ 85*(9*C-4*Z-20)≥O ∧ 9*C≥4*Z+21 ∧
      9*(C+Z+O)≥19*Z+15:=by
  have weak:85*(9*C-4*Z-20)≥O:=by omega
  have cheap:3*C≥4*Q+8:=by omega
  have strong:9*C≥4*Z+21:=by
    by_cases h:O=0 <;> omega
  omega
#print axioms localSlack
#print axioms globalSlack
end Corner78
