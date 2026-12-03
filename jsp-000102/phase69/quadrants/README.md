# Heavy holes at two coordinate cuts

Let h be the 88-edge direction of A. Fix a pair of other coordinates i,j and cut along them. Each of the four rooms is a physical six-cube with 32 vertical positions. Its five remaining ordinary directions have at most C(k) edges when k vertical positions are missing. [All 33 sharp prices and physical endpoints](../quarter/README.md)

QuarterCuts69.lean proves on the original labelled Q8 that the four five-direction totals sum to 425 and that the row and column sums of holes are the physical one-coordinate margins. Lift69.lean supplies a six-cube graph for every room and identifies the hole count, edges and square exclusions, for all placements of the three named directions. The only external assumptions of Lift69.twoTwelves are the four uniform upstream bounds in Quarter69.UpperInputs, the actual direction counts and the two margins. If both chosen sides have twelve holes, the intersection count k must satisfy

    425 <= C(k) + 2 C(12-k) + 112.

For k=0 through 12 the right sides are 416, 419, 422, 425, 428, 427, 424, 421, 420, 411, 402, 393, 384. Thus only 3, 4, 5 survive. The equality conditions at 3 give horizontal counts 95,109,109,112. Along the selected twelve-hole shore at least 246-95-109=42 joining edges are required. The independent [overlap-three calculation](../overlap3/README.md) proves the sharp upper bound of 40 on this interface. Boundary69.fourOrFive assembles the exclusion on the original cube, taking the local interface bound and the 246 threshold as explicit inputs. [Paper69.twoTwelves](Paper69.lean) discharges both of these local hypotheses for any actual square-free eight-cube with the seven light counts and specified twelve-hole margins. [ShoreLower69.floor](ShoreLower69.lean) obtains 246 by splitting the opposite shore into two genuine six-cubes and using the 510-edge ordinary total. [Interface69](Interface69.lean) extracts the two physical rooms and joins and proves the count and square identities. It transports the test for sites with no common bond under a marked isometry, permitting exchange of the two sheets. The external hypotheses in the final theorem are Quarter69.UpperInputs and Interface69.markedCover. The latter says the physical 132-edge six-cubes with 23 vertical edges have charts in the 122-row six-cube census with a marked direction. Lean verifies the test on those charts. The resulting possible intersections are four and five. Existence at either size in Q8 remains open.

Separately, every room has at least three holes by the [two-hole exclusion](../thin2/README.md). If a twelve-hole shore has 248 ordinary edges, the complete 300-edge census makes each of its ordinary cuts six plus six, so no other light axis has a twelve-hole side. The [catalogue geometry](../balance/README.md) also implies 15 to 25 on both sides of each near ordinary column of size 44.

## Full A formula

The first encoding starts at the standalone phase-56 physical A formula. The edge fields and eight exact sums are inherited directly; only the heavy-axis label is fixed. For each of the 21 pairs of light axes take the 32 actual heavy-edge variables of each of its four rooms. A unary forward totalizer for the selected heavy edges forces threshold 32-k when the room has at most k holes. The table stops changing after k=12. Of the 13^4 ordered truncated tuples, 23,943 have sum of capacities below 425. full_a.py verifies that the 414 maximal forbidden boxes cover exactly this set. For each box a clause forbids all its relevant selected-edge thresholds being true. Every physical graph outside these boxes can use true cardinalities as auxiliary variables. This proves coverage even though the auxiliary encoding only uses the forward direction.

The strengthened encoding also forbids at most two holes in any room. If a room has at most three and its two neighbors have at most nine each, both incident facet sides have at most twelve. The published project bound of at least twelve on each side forces equality and intersection three, which is excluded above. This yields 168 further clauses. The two variants have 16,496 variables and 81,462 or 81,630 clauses. CaDiCaL and Glucose returned UNKNOWN on all four runs, at 50,000 requested conflicts each. No global A branches were counted as closed by those runs.

~~~sh
python3 -B full_a.py
python3 -B full_a.py --sharp
~~~

The two commands reconstruct the original DIMACS digest. Install python-sat from the phase69 requirements. The hashes, actual counts, CPU and memory are in [full_a.json](full_a.json) and [sharp_a.json](sharp_a.json).
