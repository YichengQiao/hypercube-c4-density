# Projection of the rounded four-face query without fixing a facet library

For a physical legal four-cube \(F\), let \(Z(F)\) be the integer query from the published eight-dimensional upper certificate, positive denominator \(64,512,000,000,000\). The stage-61 complete marked enumeration recorded \(U_a=\max_{|F|=a}Z(F)\) for all edge counts \(a\). For \(G\subseteq Q_8\) with direction profile \((88,85^7)\), write \(T=\sum_{F\subseteq Q_8,\dim F=4}Z(G|_F)\).

**Result.** \(T\le-82,961,648\). The crude per-face maximum gives \(-41,932,800\). Heterogeneity of the direction totals accounts for part of the improvement. The additional five-face calculation improves the four-dimensional disjoint-slice bound of \(-82,526,080\). The entire improvement in normalized average score is only \(366329/645120000000000\). The exact side-price comparison removes zero of the previous 239,830 degree pairs on its own. This supplies an explicit limitation of this scalar relaxation. The best pair-specific scores under fixed known seven-faces can be much stronger. [Four-face table](../../phase61/upper/pricing.json) · [Exact profile comparison](check.json)

For each five-cube of size \(a\le53\), its two four-faces normal to axis \(i\) have counts \(b,c\) with \(b+c=a-k_i\), where \(k_i\) is its \(i\)-axis count in \([0,16]\). Their sum of scores is at most \(\max_{b+c=a-k_i}(U_b+U_c)\). Summing the five bounds subject to \(\sum k_i=a\) gives an integer max-plus relaxation.

For \(a\ge54\) the local optimization is exact. A least-used axis has at most \(\lfloor a/5\rfloor\) edges. The two layers together contain at least 44 edges, and each has at most 24. Thus the smaller layer belongs to the complete 4,651 four-cube representatives of size at least 20; the larger is among the 7,752 labelled choices of size at least 22. The vertical positions form any independent set of their intersection. We enumerate every such set satisfying the least-axis, ordering and size constraints and directly price its ten physical four-faces. The 54-edge case uses exactly the same layer domain as the earlier 55/56 census. The new calculation checks 273,144 candidate boards, including choices with no admissible joining set. The following maxima have explicit attaining witnesses. [Witnesses and receipts](five.json)

| Five-cube edge count | Anchored completions | Maximum of its ten scores |
|---:|---:|---:|
| 54 | 103,483 | −949,920 |
| 55 | 1,817 | −889,664 |
| 56 | 42 | −948,992 |

For each five-axis set the eight parallel five-faces partition the edges in those directions. Their edge counts sum to 425 for each of the 21 light-only sets, or 428 for each of the 35 remaining axis sets. Summing the five-face bounds with these exact integer totals gives \(-5,775,872\) and \(-6,015,808\) respectively. Each four-face belongs to four five-faces, giving \((21(-5,775,872)+35(-6,015,808))/4=-82,961,648\). The analogous four-axis computation has 16 parallel faces, total 340 or 343, and 35 instances of each. Those two maxima are \(-1,149,952\) and \(-1,207,936\). [Dynamic program](aggregate.py)

An exploratory close-to-maximum scan also recorded all marked outputs with \(Z\ge-10^{10}\). There are 345 marked completions, forming 85 four-cube isometry types and 25,112 labels. The isometry code expands each retained output under all 384 axis permutations and translations. The high-density five-cube witnesses show that an individual 54-, 55- or 56-edge five-face may have all ten scores within one million units of zero. The scalar near-maximum contact condition therefore has genuine high-density five-dimensional realizations.

The public checkout supports the following commands from this directory. The first three use bundled inputs. For the last, supply the three SHA-256-pinned upstream files as documented in the previous release. [Oracle file names, hashes and original source](../../phase61/upper/sources.md)
~~~sh
python3 -B contact5.py
python3 -B aggregate.py
python3 -B geometry.py
python3 -B scan.py --oracle-dir /path/to/three-pinned-files
~~~
The alternative full-tree high-layer rebuild, `python3 -B price5.py`, uses the research archive’s phase-19 four-cube inputs and Zhou's three byte-pinned oracle files in `sources/upper683`; the five-face evaluation uses C++20. On the recorded run the five-cube enumeration and literal scores used 3.462 CPU seconds, 7.751 elapsed seconds and 253,480 KiB peak child RSS.

There is a smaller portable second proof of all three high-layer maxima from the 345 marked contact scores. A four-face outside this table and its isometric images has score below −10,000,000,000. Every other four-face has negative score. Thus any five-cube attaining even −1,000,000 must have ten contact faces. Take one least-used direction, normalize its smaller layer to a contact representative, and run the independent-set join against every larger eligible labelled contact face. Read all eight transverse faces directly. This retains 16, 45 and 20 all-contact anchored completions of the three sizes. Their exact maxima agree with the first proof. A separate physical reconstruction of the three original witnesses checks each of their 80 squares and ten prices. The standalone `python3 -B contact5.py` uses only this directory, Python's standard library and C++20. It used 0.603 CPU seconds, 1.502 elapsed seconds and 109,704 KiB peak child RSS. It verifies the optimization conditional on the scored contact table; `scan.py` regenerates that table from the complete literal oracle. [Independent check](contact5.py) · [Witness scores and receipt](contact5.json)

No finite optimization result in this note is needed for the full-vertex theorem.
