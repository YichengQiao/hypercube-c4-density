import Density
import Orbit
namespace Row353
/-- No dense square-free graph of the concrete normalized 53-face type, conditional
    solely on the independently enumerated four-edge transversal theorem. -/
theorem canonical_exclusion (h4 : NoSmallEmptyCover) (g : Graph) (hg : 683≤edgeCount g)
    (hc : SquareFree g) : ¬Orbit.canonicalSyndrome g := by
  intro ht
  exact chart_exclusion h4 g hg hc Orbit.checkedRelabel (Orbit.canonicalPull g ht)

/-- The same statement after any physical edge permutation verified to send each
    square to a square. This is an implication for graphs on all 1,024 edges. -/
theorem canonical_orbit_exclusion (h4 : NoSmallEmptyCover) (g : Graph) (hg : 683≤edgeCount g)
    (hc : SquareFree g) {m : Nat → Nat} (hm : PhysicalRelabel m) :
    ¬Orbit.canonicalSyndrome (pull m g) :=
  canonical_exclusion h4 (pull m g) ((relabel_count g m hm).symm ▸ hg) (relabel_clean g m hm hc)
#print axioms canonical_exclusion
#print axioms canonical_orbit_exclusion
end Row353

