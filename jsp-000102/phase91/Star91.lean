import Std
namespace Star91
def squares (l:List Nat):=(l.map (fun n=>n*n)).sum
def raised (l:List Nat):=(l.map (fun n=>(n+1)*(n+1))).sum
theorem increment (l:List Nat):raised l=squares l+2*l.sum+l.length:=by
  induction l with
  | nil=>rfl
  | cons x xs ih=>
    change (x+1)*(x+1)+raised xs=x*x+squares xs+2*(x+xs.sum)+(xs.length+1)
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
def pairCost (a b:List Nat):=raised a+squares b
/-- Remove the four selected units first so that the before and after
    values are obtained by raising one of the lists or the other. -/
theorem filter (a b c d:List Nat)(p q r s rem:Nat)
    (verts:a.length=b.length)(axes:c.length=d.length)
    (best:pairCost a b≤pairCost b a)
    (tie:pairCost a b=pairCost b a→pairCost d c≤pairCost c d)
    (v:p+b.sum≤q+a.sum+rem)(k:s+c.sum≤r+d.sum+rem):
    p≤q+rem ∧ (p=q+rem→s≤r+rem):=by
  unfold pairCost at best tie
  rw [increment a,increment b]at best
  rw [increment a,increment b,increment c,increment d]at tie
  omega
#print axioms increment
#print axioms filter
end Star91
