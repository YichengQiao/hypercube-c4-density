# All 300-edge square-free seven-cubes with a 52-edge direction

**Every such graph has odd occupancy on all 672 coordinate squares. There are exactly 74 cube-isometry classes**, with 5,529,600 labelled graphs for a distinguished heavy direction and 38,707,200 if that direction may be any of the seven axes. This statement allows arbitrary horizontal and vertical edge choices. It concerns the equality case of the previous bound of 300 with that column weight. [Phase 68 bound and equality construction](../../phase68/next12/README.md)

For the eight-dimensional profile A, cut along a light axis and suppose the near shore has 12 heavy holes and 248 horizontal edges. Its far shore has 262 horizontal edges and 36 heavy edges. The classification gives the following complete list of near types; viability of the far side and 85 actual outer crossings is a separate problem.

| ID | Twelve-hole Q6 mask (hexadecimal) | Actual near horizontal counts | Required far horizontal counts in corresponding order | Actual near classes |
|---:|---|---|---|---:|
| 9 | 71880e0000118 | 40,40,40,40,44,44 | 45,45,45,45,41,41 | 12 |
| 14 | 118600180061880 | 40,40,40,40,44,44 | 45,45,45,45,41,41 | 6 |
| 55 | 7e00018800118 | 40,40,40,42,42,44 | 45,45,45,43,43,41 | 20 |
| 91 | 118600180061880 | 40,40,40,42,42,44 | 45,45,45,43,43,41 | 20 |
| 261 | 124480180122480 | 40,40,42,42,42,42 | 45,45,43,43,43,43 | 16 |

## Projecting all twelve-hole masks

Let H be the missing heavy edges, addressed by the 64 vertices of Q6. Each of the six ordinary directions contributes at most 44 horizontal edges, since a doubly occupied slot requires an incident hole. Choose one least ordinary axis and place it last. Its other five axes have at most 208 horizontal edges by the two five-dimensional-half bounds proved in stage 68. The least count is consequently 40 or 41, and there are 13 possible sorted spectra at total 248.

If the two halves contain k and 12−k holes, choose k≤6. For k≤3 the combined maximum is 204, too small. For k=4,5,6 the separate upper bounds are respectively 100+108, 101+107, 104+104. Accordingly the combined five-axis quota is 208 when the least column is 40 and 207 otherwise. Intersect these with the actual ten four-face bounds on each half, normalize a smaller half by a five-cube isometry and retain every physical placement of the other half. Equal halves may be taken in either order. The two quotas leave 122,100 and 1,695,540 joint placements respectively, before applying the remaining projection tests.

For each nonempty subset of up to four of the six ordinary directions, the corresponding column sum is bounded by the sum of the previously verified prices of the parallel subcubes at their actual hole masks. sections.py takes all orders of the five undistinguished axes and leaves 7,868 actual (H,ordered quota) rows. cut_audit.py independently generates the half subsets, uses the explicitly listed five-cube isometries and direct intersection tests, and reproduces all 7,868 rows before any further quotient. Both use the same earlier table of exact one- to four-dimensional capacities, the six-cube extremal catalogue and the five-hole bound of 101. [Input and previous certificates](../../phase68/next12/README.md)

Translations and coordinate permutations on Q6 act jointly on the twelve holes and the six direction quotas. classes.py uses all 720 coordinate orders and 64 translations in canonicalization, yielding 597 charts. physical.py on all 597 charts produced 592 independently checked DRAT refutations and five explicit physical witnesses. The five live charts above are the entire list. The 7,868 rows count representatives after a least-axis and five-cube normalization; they are not a count of all labelled Q6 masks.

## Proving odd occupancy and enumerating every solution

The physical CNF has a Boolean variable for each of the 384 horizontal edges. Both horizontal layers have all of their square exclusions. A pair of corresponding horizontal edges can both be present only when at least one of the two vertical addresses is a hole. Within a two-copy slot the deficit counts each absent edge; elsewhere it counts one precisely when both horizontal copies are absent. Per-direction upper bounds on deficits impose the actual six direction quotas. Lower quota constraints suffice because their sum is already 248 and the preceding stage establishes that as a global maximum at 52 heavy edges. Certificates are numerical proofs for these physical instances, separate from the geometric reduction.

For each of the five live charts, even.py adds 672 face selectors, at least one true. For each concrete face its selector implies that its occupancy, counting the fixed heavy bits, is even. A counterexample to all-odd occupancy would satisfy this formula. The five UNSAT proofs all replay through C drat-trim. Thus every actual extremizer lies in the following elementary odd-sign representation.

Use the Q6 edge signs with direction i sign equal to (−1) raised to the number of active lower coordinates. Each square has negative sign product. A lower layer with odd occupancy is exactly a vertex switching of the reference signs, since the quotient signs have trivial square products and the square boundaries generate the cycle space of the cube. The upper horizontal sign equals the lower one when exactly one endpoint is a hole, and is opposite otherwise. For fixed signs on H, a sign at y outside H has maximum contribution |t(y)|, where t(y) sums the signed contributions of its neighbors in H. The full horizontal count is 192 plus the signed boundary sum; an attaining graph has gain 56. No choice of inner signs can give maximum above 56, for it would produce a square-free Q7 contradicting the previously certified upper bound. Enumerate the 2,048 inner assignments modulo global reversal, then only the unconstrained outer signs where t(y)=0. Check all six column counts and reconstruct every one of the 672 physical squares. The five charts give 128, 128, 256, 256 and 512 different physical edge words respectively.

closure.py gives a second completeness argument for these five charts, independent of this representation and the even-face CNFs. It uses the earlier axis-major physical SAT encoding. A reduced Boolean decision diagram recognizes the varying bits of the listed physical graphs, with common coordinates checked separately. The final clause requires disagreement on a common bit or rejection by the diagram. All five resulting outside-catalogue formulas were refuted; every static proof was checked by C drat-trim. For a decision node z at variable v, its four clauses are exactly z equivalent to (if v then hi else lo). The negative result proves completeness of the explicit edge list for each live chart.

The direction of weight 52 is unique. Among the 92,160 isometries preserving its direction, a chart stabilizer permits a Q6 translation and permutation preserving both H and its six quotas, and an arbitrary exchange of the two heavy sheets. The five group orders are 16, 32, 16, 16 and 32. shapes.cpp explicitly acts on every bit of each word and verifies that all images are in the same input list and that the resulting orbits partition it. Multiplying each chart's word count by 92,160 divided by its stabilizer order gives the stated labelled count.

## Using the catalogue

catalogue.json.gz contains 74 representatives in its checked.representatives array. Each entry is [chart ID, hexadecimal 384-bit word, within-chart orbit size]. For that ID, classes.json.gz gives [hexadecimal 64-bit hole mask, ordered six direction quotas, earlier geometric multiplicity]. On each address x=0,…,63, take directions i=0,…,5 with x_i=0 in ascending order. The next two bits of the word represent (x,x+2^i) and (x+64,x+64+2^i). The least significant bit comes first. Append (x,x+64) precisely when bit x of H is zero. The function physical.graph reconstructs this ordinary 300-edge list directly. odd-words.json.gz gives all 1,280 physical words in the five fixed charts.

Atlas69.lean transcribes the 74 actual graphs into 128-bit per-direction endpoint masks. It checks invariance when toggling the relevant endpoint coordinate, each physical column count from the number of marked endpoints divided by two, and all physical square parities by bitwise XOR at every vertex and direction pair. The bit count adds adjacent bit fields of successively doubled width. Atlas69.physical was checked by Lean 4.19.0 using kernel reduction; its printed axiom set is [propext]. Catalogue completeness uses the independently documented projection and DRAT checks.

## Replay and cost

Use Linux/WSL, Python 3, g++ C++20 with BMI2 and gcc; add python-sat for the optional axis-major cross-check and for discovery. All commands are run in this directory. Replaying archived proofs on the primary route needs only Python's standard library. Each of the following commands is read-only by default.

    python3 -B sections.py
    python3 -B cut_audit.py
    python3 -B classes.py
    python3 -B physical.py --cap 1 --budget 10000
    python3 -B even.py
    python3 -B gauges.py
    python3 -B shapes.py
    python3 -B lean_source.py
    lean -j1 Atlas69.lean

The separate, slower set-membership check is:

    python3 -B closure.py

The C checker source is at cube8-c4/proof/q6_recheck/drat-trim.c. The primary horizontal encoding is imported from phase68/next12/labelled.py; the independent one is in phase68/h11sat/solve.py. Geometric dependencies are phase63/transfer/caps.txt, phase68/joint/boards.cpp, phase68/next12/cuts_independent.cpp, and phase68/eleven/canonical.cpp. The sample trace in this directory is exploratory and is unnecessary for the complete results.

| Computation | CPU seconds | Wall seconds |
|---|---:|---:|
| Full first projection | 1.129 | 1.599 |
| Independent physical projection | 2.207 | 3.074 |
| Canonicalization | 0.513 | — |
| All 597 physical decisions, including 592 C-checked refutations | 26.214 | 26.847 |
| Five even-face formulas and C certificates | 1.266 | 2.271 |
| Gauge construction and full physical check of 1,280 graphs | 0.979 | 1.993 |
| Final physical group action | 0.526 | 1.388 |
| Lean kernel check of all 74 representatives | — | 5.805 |
| Additional independent outside-catalogue formulas and C checks | 31.697 | 32.593 |

The largest recorded single-child peak for the primary projection was 219,276 KiB. The additional cross-check's CPU figure excludes final gzip compression; it took more CPU than the remaining part of the initial 60-second trial budget. The primary conclusion and its five even-face checks had already finished within that budget. The result leaves the eight-dimensional unrestricted extension question open.

