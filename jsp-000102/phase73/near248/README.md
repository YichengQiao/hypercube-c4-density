# A marked 51-edge column with 248 other edges on Q7

These computations distinguish projected necessary conditions from lists of actual graphs. They do not assume that a conjectured 683-edge Q8 exists. Mark the last coordinate and identify the 13 missing positions with a subset H of Q6. Let q record the edge counts of the six ordinary directions. A slot is an ordinary Q6 edge with two copies, one on either side of the marked axis. Its capacity is 1 if both marked edges are present, and 2 otherwise.

## Hole and quota projections

For any one direction the total slot capacity is at most 32+13. Any four directions have at most 170 edges, by the four-dimensional capacity table applied on each of four parallel faces (at most 36+2k with k holes). The five-dimensional horizontal capacities C(k) in ../../phase69/quarter give at most 211 on any five directions, by maximizing C(k)+C(13−k). These facts put the minimum of q between 37 and 41. Across a minimum direction there are at least 207 other edges, so the smaller part of its hole split has at least four holes. The latter bound is used **only for such a minimum direction**.

collect.py specializes the physical scans in ../../phase71/column. It uses the same face capacities and necessary high-prism data at sizes 131 and 132. It checks all six directional quota splits for both complementary facets. Tied minimum axes can be put in order of the smaller part of their hole splits. After this scan, translate H so the majority bit in each position is zero. Since its size is odd, this fixes the translation uniquely. Sort coordinates by their histograms of point weights among holes with bit one and test every ordering of tied entries. Take the minimum pair of transported mask and quota. Rows in near37 through near41 have format H, multiplicity, six quotas. Multiplicity counts scan occurrences before final orbit reduction.

| Minimum | Initial joint orbits | After integer price tests |
|---|---:|---:|
| 37 | 2,425 | 1,863 |
| 38 | 4,505 | 3,347 |
| 39 | 143,289 | 90,876 |
| 40 | 140,866 | 69,327 |
| 41 | 56,419 | 25,903 |
| Total | 347,504 | 191,316 |

Distinct hole orbits fall from 32,269 to 11,068. Surviving entries are an upper cover. For the complete physical classification at minimum 37, see ../min37. That classification has a second proof independent of all these scans.

For each ordinary address face f of dimension 2 to 5, write c(f) for its capacity from ../../phase63/transfer/caps.txt or C. Choose arbitrary nonnegative integer weights W(f). A slot j has residual r(j) equal to 100,000 minus the sum of weights over faces containing it. Any feasible filling requires

    24,800,000 ≤ Σ_f W(f)c(f) + Σ_i top(q_i,r on direction i).

Here top adds the largest q_i entries, repeating each slot's residual according to its capacity. This follows by assigning the full weight 100,000 to each selected edge and using the capacities to bound the face part. LP fitting supplies candidate weights. Only the integer inequality removes entries. audit.cpp independently uses a threshold t at the q_i-th largest entry and evaluates the sum as q_i t plus the sum of the positive parts above t with multiplicities. audit.py checks every survival list. Its survivors() returns mask-to-quota lists.

## Exact subfamilies

A nonmaximal marked column has an addable hole. Adding it gives the previously classified 52+248 family in ../../phase69/near248. Every coordinate of its new twelve-hole mask splits 6+6. Thus the removed hole is uniquely identified as the majority-bit vector of the original thirteen holes. Conversely, deleting any marked edge of a parent graph gives a nonmaximal example. The uniqueness of restoration reduces duplicate removal to the action of each parent's stabilizer on its marked edges. unsat.py counts 3,120 resulting graph orbits, or 287,539,200 labelled graphs with fixed marked axis. Here “unsat” means an unsaturated marked column. There are only 56 corresponding joint mask/quota types on 12 masks. A type may also admit saturated graphs. Each nonmaximal graph has exactly six even squares because the parent has only odd squares. The promotion argument applying this to Q8 requires the separate premise in phase72.

For the all-odd subfamily, all seven column sums have the same parity. Indeed for any pair of directions each of their edges belongs to exactly one square of that pair, and there are 32 such squares. Test the 23,315 initial masks that admit an all-odd quota. On the lower sheet write the sign of an edge as

    σ(x) σ(x+e_i) J_i(x),       J_i(x) = (−1) ^ (sum of bits before i).

Positive sign means selected. This parametrizes every odd-square lower sheet exactly twice. To see this, divide two signings with odd square products. Path products of the ratio are independent of the path since coordinate steps can commute across squares and repeated steps cancel. The resulting vertex signs are unique up to simultaneous reversal.

Across a boundary edge of H the upper sheet agrees with the lower one. On every other edge it is complementary. This enforces all vertical odd squares, and the ratio of upper to lower on horizontal edges is a constant sign times a vertex-sign coboundary, preserving odd squares there. The total number of ordinary edges is therefore 192 plus the sum of the lower signs over the boundary of H. Split that boundary according to the parity of its hole endpoint. For each part enumerate the signs on its holes and maximize independently at each exterior vertex, counting both choices at ties. No sum can exceed 56 by the 51-column bound in phase71. For sums of 56 multiply the two counts and divide by two. The labelled total also includes the number of images of the hole mask.

There are 2,354 feasible hole orbits and **65,873,313,792 labelled all-odd graphs** with fixed marked axis. Two lower spin assignments have identical slot occupancies precisely when their ratio is constant on each boundary component, including isolated vertices. Consequently there are 89,465 distinct occupancy lists across canonical mask frames, yielding 2,120,320 fillings in those frames or 2,159,553,024 labelled mask/occupancy pairs. atlas.py fixes one spin per component. Each atlas.json.gz row is H, the number of achieved quota orbits, then a list of representative lower spins. Component reversals modulo simultaneous reversal recover every filling. The 7,778 achieved quota orbits are checked against the price test.

## Physical controls and replay

From this directory in WSL/Linux, with Python 3.11+, GCC/G++ and a CPU supporting BMI2, run

    python3 -B find.py
    python3 -B mixed.py
    python3 -B collect.py 37 38 39 40 41
    python3 -B ledger.py
    python3 -B unsat.py
    python3 -B odd.py
    python3 -B trit_count.py
    python3 -B audit.py
    python3 -B atlas.py

q7.edges is a saturated all-odd 299-edge graph. mixed.edges has 16 even squares and a saturated marked column. Both files use raw undirected vertex pairs. mixed.py also checks all eight positives from a bounded solver sample and the nonmaximal phase71/column/q7-299.edges. The optional sample.py needs python-sat 1.9.dev25, CaDiCaL195 and the C drat-trim source. It tests 104 selected grouped cases at minimum 37 or 38. There were 59 checked UNSAT, 37 UNKNOWN and eight SAT. Its negative proofs are regenerated and hash checked. Those sample results are unused by the price reduction and physical classification.

The separate optional price.py rechecks take arguments 0 500 and 500 32269. Only refitting needs highspy. The two fits together cost about 220 CPU seconds. The initial scan cost about 106 CPU seconds across successful batches, excluding an interrupted first attempt on minimum 40. Integer audit cost 4.651 CPU seconds and peaked at 422,584 KiB. The all-odd counting and atlas runs cost 2.378 and 2.705 CPU seconds. Numerical LP optimality and solver timeouts supply no exclusion. Upstream capacity and census results are inherited. These programs give native finite checks without a new Lean proof.
