import Spread77
namespace Glue77
open Payers77
set_option maxHeartbeats 1000000

-- Smallest total size of a cut for 0, 1, 2, 3 minority sites on disjoint Q6.
def profile (l : Nat) := if l=0 then 0 else if l=1 then 6 else if l=2 then 10 else if l=3 then 14 else 15
theorem sumProfile (a b : Nat) : profile (a+b) ≤ profile a + profile b := by
  by_cases sa:a≤3
  · by_cases sb:b≤3
    · have t:∀c d:Fin 4, profile (c.val+d.val) ≤ profile c.val + profile d.val:=by
        decide +kernel
      exact t ⟨a,by omega⟩ ⟨b,by omega⟩
    · have t:profile b=15:=by simp [profile, show b≠0 by omega,show b≠1 by omega,
        show b≠2 by omega,show b≠3 by omega]
      rw [t]
      have u:profile (a+b)=15:=by simp [profile, show a+b≠0 by omega,show a+b≠1 by omega,
        show a+b≠2 by omega,show a+b≠3 by omega]
      omega
  · have t:profile a=15:=by simp [profile, show a≠0 by omega,show a≠1 by omega,
      show a≠2 by omega,show a≠3 by omega]
    have u:profile (a+b)=15:=by simp [profile, show a+b≠0 by omega,show a+b≠1 by omega,
      show a+b≠2 by omega,show a+b≠3 by omega]
    omega

-- Full-odd repair via the same square and vertex sums in eight dimensions.
theorem full (r a D Q B C N S k g : Nat) (big : 683 ≤ g)
    (delta : k+r=g+a) (odd : Q+3*k=2048)
    (squareSum : D+2*B+2*C ≤ 7*(r+a)+2*N)
    (vertexSum : 10*r ≤ S+Q+C) (edgeSum : S+N=7*r+B) :
    D+2 ≤ 7*r+a := by omega

theorem noEven (x y : Instance) (l disc g ordinary dij : Nat)
    (big : 683 ≤ g) (shares : ordinary ≤ 4*133+3)
    (planar : g+dij ≤ ordinary+3*64)
    (cut : profile l ≤ disc) (cap : disc ≤ 6+x.a+y.a)
    (even : 64 ≤ dij+6+x.a+y.a+l) : False := by
  have a:=x.fourAdds
  have b:=y.fourAdds
  unfold profile at cut
  repeat' first | omega | split at cut

-- Drop the higher weighted cost on the six shared directions.
structure Weight (A l disc r a D : Nat) where
  commonR : Nat
  commonA : Nat
  dropped : Nat
  isop : profile l ≤ disc
  common : disc ≤ commonR + commonA
  rc : commonR ≤ 6
  ac : commonA ≤ A
  expensive : 7*commonR+commonA ≤ 2*dropped
  repair : 7*r+a+dropped ≤ 42 + A + 7*l
  bound : D+2 ≤ 7*r+a

theorem maximum (A l disc r a D : Nat) (p : Weight A l disc r a D) (small : A ≤ 8) :
    D ≤ 44+A := by
  obtain ⟨u,v,t,i,c,f,g,h,j,k⟩:=p
  unfold profile at i
  repeat' first | omega | split at i

theorem noPair (x y : Instance) (l disc r a D : Nat) (p : Weight (x.a+y.a) l disc r a D)
    (lo : 53 ≤ D) : False := by
  have u:=x.fourAdds
  have v:=y.fourAdds
  have w:=maximum _ _ _ _ _ _ p (by omega)
  omega

-- Alternatively drop the higher number of edits on the shared directions.
theorem noPairDistance (x y : Instance) (l disc r a dropped : Nat)
    (cut : profile l ≤ disc) (cap : disc ≤ 6+x.a+y.a)
    (large : disc ≤ 2*dropped)
    (stitch : r+a+dropped ≤ 6+x.a+y.a+l)
    (removed : r ≤ 6+l) (odd : a+1 ≤ r) (distance : 13 ≤ r+a) : False := by
  have u:=x.fourAdds
  have v:=y.fourAdds
  unfold profile at cut
  repeat' first | omega | split at cut
#print axioms noEven
#print axioms noPair
#print axioms noPairDistance
end Glue77
