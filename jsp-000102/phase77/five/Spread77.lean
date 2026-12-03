import Five77
namespace Spread77
open Core75 Degree75 Bound75 Repair75 Payers77
set_option maxHeartbeats 1000000

def rot (b : Nat) := b % 4
def sig (b : Fin 16) (i : Nat) := b.val.testBit (rot i)
def tally (s : Nat → Bool) := (s 0).toNat + (s 1).toNat + (s 2).toNat + (s 3).toNat
def removed (g r : Fin 16) (i : Nat) := sig g i && !sig r i
def flips (g r : Fin 16) := tally (fun i => sig g i ^^ sig r i)
def blockers (g r : Fin 16) := tally (fun i => removed g r i && sig r (i+1) && sig r (i+3))
def nils (g r : Fin 16) := tally (fun i => removed g r i && !sig r (i+1) && !sig r (i+3))
def meet (g r : Fin 16) := tally (fun i => removed g r i && removed g r (i+1))
def defect (g : Fin 16) := 1 - tally (sig g) % 2

theorem square : ∀g r : Fin 16, tally (sig g) ≤ 3 → defect r = 0 →
    defect g + 2*blockers g r + 2*meet g r ≤ flips g r + 2*nils g r := by
  decide +kernel

theorem vertex : ∀m d : Fin 9,
    5*m.val ≤ m.val*d.val + charge d.val + m.val*(m.val-1)/2 := by
  decide +kernel

-- B: blockers, N: nils, C: meetings, S: sum of repaired degrees with
-- removal incidence multiplicities, J: crossing incidences at removals.
structure Counts (r a w q h : Nat) where
  B : Nat
  N : Nat
  C : Nat
  S : Nat
  J : Nat
  squareSum : h + 2*B + 2*C ≤ 6*(r+a) + 2*N
  vertexSum : 10*r ≤ S + q + C
  edgeSum : S + N = 6*r + B + J
  crossings : J ≤ r+w

theorem horizontal {r a w q h : Nat} (v : Counts r a w q h) :
    h ≤ 6*a + 2*w + 2*q := by
  have b:=v.squareSum
  have c:=v.vertexSum
  have d:=v.edgeSum
  have e:=v.crossings
  omega

theorem small (p : Instance) (h : Nat) (v : Counts 3 p.a p.W (Q p.E) h) :
    h ≤ 28 ∧ 3+p.a ≤ 7 := by
  have a:=p.fourAdds
  have b:=p.limit
  have c:4≤Q p.E+Q p.F:=(Sectors76.entire p.r p.k p.odd).2
  have d:=horizontal v
  omega

theorem noThree (x y z : Instance) (D a b c I : Nat) (lower : 53 ≤ D)
    (hx : Counts 3 x.a x.W (Q x.E) a)
    (hy : Counts 3 y.a y.W (Q y.E) b)
    (hz : Counts 3 z.a z.W (Q z.E) c)
    (incidence : 2*D ≤ a+b+c+I)
    (internal : I ≤ (3+x.a)+(3+y.a)+(3+z.a)) : False := by
  have u:=small x a hx
  have v:=small y b hy
  have w:=small z c hz
  omega
#print axioms square
#print axioms vertex
#print axioms noThree
end Spread77
