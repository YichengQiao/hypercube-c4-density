# A short edit meets at least five even squares

Let $G$ be a square-free 683-edge subgraph of the eight-cube with exactly 53 even-occupancy coordinate squares. There exists a nearest fully odd graph $H$ at distance 15 such that **at least one edited edge lies in five or six even squares**. The minimum loss over all shortest words is one or two. This is a computer-assisted conclusion for every direction profile. It does not assert the conclusion for every nearest graph.

The [earlier results](../../phase80/connected/README.md) supply the universal distance floor 15, the matching distance ceiling at 53, and the exclusion of zero loss. We also use the bounds of at least five defects per direction, at most nine edits per direction, at least nine empty squares, at least five edges needed to hit all empty squares, and at most 682 edges for any fully odd graph. The older proofs and their evidence boundaries apply unchanged.

## Why this enumeration covers the remaining case

Write $W=G\triangle H$. A defect is a square with an odd number of edits. Cancellation $C$ is the sum of the integer parts of half the edit count per square. Thus $7|W|-2C=53$ gives $C=26$. An edit has loss $\ell$ equal to the number of incident squares with two or four edits. It meets $7-\ell$ defects. Deleting it reduces cancellation by $\ell$. The loss sum is $2C-2f_3$, where $f_3$ counts squares with three edits. Every shortest word has some loss at most three.

Suppose every shortest word has minimum loss three. Peel one such edge, leaving 14 edits and cancellation 23. The residual minimum is at least two since a pair of edges shares at most one square. The reverse growth uses the following lower thresholds for $C$ in order at sizes 1 through 15.

~~~
0 1 2 3 4 6 8 10 12 14 16 18 20 23 26
~~~

Here is the justification at the delicate sizes. In each square match the edits into arbitrary disjoint pairs, leaving at most one unmatched. This gives a simple auxiliary graph on edits with $C$ links. Each edit's loss is at most its auxiliary degree. If a removed edit has degree equal to loss, the remaining pairs realize the new cancellation exactly.

* If size 14 has minimum loss two, size 13 retains 21. Removing a minimum of at most two and then a minimum of at most three suffices when the first removal leaves 19 or 20. If the minimum at 13 is three, at least ten auxiliary vertices have degree three, with an adjacent pair among them. Remove one of that pair, leaving 18. Its neighbor now has loss at most two, giving at least 16 at size 11.
* Otherwise size 14 has minimum three. At least ten auxiliary vertices have degree three, giving at least 30 incidences against at most 16 at the others. Some degree-three vertex has two degree-three neighbors. Remove it, leaving 20. If the new minimum is less than two, the next removal retains at least 19 and at least 16 at size 11. Otherwise one of the neighbors is minimum with loss two, and its removal again retains exact agreement with the auxiliary count. The other neighbor has loss at most two, as required.

Below size 11 use minimum loss at most $\lfloor 2C/n\rfloor$ and monotonicity of the residual lower bound. The smallest two sizes can be generated from one fixed edit by isometry. No connectivity restriction is imposed on intermediate sets. The [pilot note](PILOT.md) explains the forced-insertion lookahead, upper thresholds and tied-cut search. Every subset of a shortest word is itself shortest for its own square parity. This justifies the elementary strict shortening tests at every prefix. Permuting axes not used in the current translated support loses no orbit. All normalizations use physical translations and permutations from [geometry.hpp](../../phase80/broad/geometry.hpp). Different words may represent the same set of defects.

## Computation

All 100 hash residues of the size-eight prefixes were processed. The 1,238,329 size-15 entries, counting repeats across shards, merge to 75,731 normalized words. There are 9,890 transfers and 65,841 remaining words. For each transfer, a separate search produced an explicit vertex cut giving a new size-15 word of lower minimum loss. **The transferred words leave this branch.** The replacement could have loss zero (53 witnesses), one (398) or two (9,439). A transfer by itself does not exclude the syndrome. Full completeness of the tied-cut search is unnecessary for the negative result, since any missed transfer only enlarges the density queue.

For each retained word the [phase 80 worker](../../phase80/connected/README.md) enumerates possible deletion sets of size five to seven and tests full union squares, parity, vertex degree costs, star exchanges, the signed odd-source field and addition blockers. The three calls use the same physical tests at increasing depth. A depth limit retains the unresolved role. No solver answer is taken on trust.

| Step | Surviving roles |
|---|---:|
| Private full squares and union capacity | 8,809,841 |
| Field depth 6 | 1,963 |
| Field depth 18 | 1 |
| Field depth 30 | 0 |

The last role before depth 30 is row 40,819 (zero-based, lexicographic byte order in the decompressed [keep.gz](keep.gz)), deletion mask 12440. Direct rechecking at depths 6, 18 and 30 took 8, 44 and 221 search nodes. The full inference uses native enumeration and constraint propagation. It is separate from the Lean proof.

## Replay

From this directory, run the following commands individually.

~~~sh
python3 -B check.py
python3 -B check.py --density
python3 -B check.py --full
~~~

The first requires only Python 3.10+ and checks all 75,731 physical words, every transfer against all square parities, and the density block input hashes. The second also reruns the independent transfer search and the complete physical density worker on archived words. The third additionally regenerates the full shape universe from a single edge. The larger commands require Linux or WSL with C++20 g++, the phase 79 and 80 sources referenced above, and a temporary folder. They use no GPU. Compressed physical words and transfer witnesses are listed separately in [keep.gz](keep.gz), [move.gz](move.gz) and [moves.txt.gz](moves.txt.gz). A witness line gives the new minimum loss and the toggled vertices in the order of the transferred words. The receipts [full.json](full.json), [witness.json](witness.json) and [judge.json](judge.json) include exact counts and hashes.

Geometry took 369.539 CPU seconds, witness regeneration 1.042 and the density computation 87.096, including compilation. Peak child RSS was 167,568 KiB, and peak driver RSS 47,484 KiB. These costs exclude preliminary samples, compression of the retained lists, Lean and subsequent checks. The full density and transfer checks were repeated from this archive with matching digests. The second run used 100.79 CPU seconds and 99.50 wall seconds. The full geometry was generated once.

## Formal scope

With Lean 4.19.0 and `Ledger80` built, run `lean -j1 Transfer81.lean`. `Transfer81.sameParity` and `Transfer81.sameLoss` prove the physical cut invariants. `Transfer81.moved` proves that a valid exposed edge in a length-15 alternative contradicts the all-three premise. `Transfer81.smaller` concludes the existence of a nearest repair of minimum loss one or two, given the lower distance bound, at least 53 defects, no zero loss and the negation of `allThree`. The latter premise comes from the native sweep and the earlier distance ceiling ensuring existence. The code, its geometric coverage and the earlier external hypotheses are outside the kernel. No profile, global upper bound or solution of the unrestricted existence question is claimed here.

