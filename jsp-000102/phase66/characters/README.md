# Every A graph meets both sides of every affine hyperplane

Cut the eight-cube along its 88-edge direction. Each omitted edge is indexed by its seven-bit address in the cut. There are 40 such addresses. For a nonzero seven-bit mask \(a\) and \(b=0,1\), count the holes satisfying \(a\cdot x=b\) in the binary field. Both counts are at least 5 if \(a\) has weight at most 5, at least 1 at weight 6 and at least 3 at weight 7. Hence the affine span of the 40 holes is the entire seven-dimensional space. This necessary condition applies to every A graph, with arbitrary face occupancies and in every coordinate labeling.

| Lean full name | What its hypotheses and conclusion cover |
|---|---|
| [Normalize66.arbitraryHeavy](Normalize66.lean) | For any actual heavy axis, any nonzero mask and either side there is a missing physical heavy edge on that side. The chart swaps the heavy bit with bit 7. The proof transports all physical edges, squares and direction counts. |
| [Physical66.profileA](Physical66.lean) | The quantitative bounds for actual 1,024-edge input, with the 88-edge axis in bit 7. |
| [Physical66.fullAffineSpan](Physical66.lean) | Nonempty intersection with both halves for every nonzero functional, in the normalized chart. |
| [Low66.allCharacters](Low66.lean) | All seven weights, for two square-free layers satisfying the crossing-square constraint. |
| [Character66.characterHigh](Character66.lean) | The high-weight degree and three-star price bounds. |
| [Geometry66.starBound](Geometry66.lean) | Physical three-cube bound on each character side of a single layer. |

The statements of the span lemmas use the affine-hyperplane characterization. For a nonempty set \(H\), the span of its differences from any \(x_0\in H\) is proper exactly when a nonzero linear functional vanishes on all these differences. This is the elementary equivalence to affine span.

For weights \(r\le5\), select two axes outside the support. Their 32 disjoint address squares split equally between the two character sides. Both layers together contribute at most six edges per square. On the side with \(n\) holes the same count is at most four plus twice the holes per square, since a doubled horizontal slot needs a missing vertical edge at one end. Thus \(170\le16\cdot6+16\cdot4+2n\).

For \(r=6,7\), work on the side opposite the \(n\) holes. It has \(40-n\) holes and \(24+n\) selected crossing edges. The active horizontal degrees over both layers on this side sum to \(85r\). The share on the \(24+n\) nonholes is at most \(r(24+2n)\), by charging a doubled slot incident to a nonhole to a hole on the opposite side. Each triple of active axes gives 16 disjoint address three-cubes. In each layer at most one of the four vertices of the given character side in such a cube can keep all three incident directions. Thus the degree sum weighted by \(\binom d3\) is at most \(32\binom r3\). On nonholes use \(\binom d3\ge3d-8\) and on holes use \(6d-20\) for \(r=6\), \(10d-40\) for \(r=7\). The resulting lower bounds \(644-12n\) and \(1190-34n\) give \(n\ge1\) and \(n\ge3\).

An independent Python verifier reconstructs each of the 3,043 previously surviving masks admitting a specified two-dimensional translation space. It measures all 127 physical linear functionals and rules out nine more orbits, representing 967,680 labelled masks. There remain 3,034 classes (446,445,440 labelled masks) after this check. Their feasibility is open. The verifier also checks each three-star inequality on the old 682-edge physical witness on both sides of every mask. [Independent replay](audit.py) · [Output and exact rejected masks](audit.json) · [Original orbit ledger](../../phase64/census/remaining.json.gz)

Run `python -B audit.py` for the independent checks. `front.py` with GCC and `project.py` with NumPy reproduce two supplementary explorations using more local bounds. The main character theorem and the independent audit require neither of those supplementary bounds.
