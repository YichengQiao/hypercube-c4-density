# Five and eight holes force at least 38 joins

Let a square-free subgraph of the eight-cube have 88 edges along $h$ and 85 along every other direction. Fix one side of a cut along $i\ne h$ on which there are 51 edges along $h$. Suppose a third direction $j$ splits the 13 missing $h$ sites on this side into groups of 5 and 8. Then **at least 38 edges along $j$ lie on this side**. This closes the all-odd case left open by the [mixed-parity test](../split58/README.md). No local maximality, extension to a parent graph, or lower bound on the other near columns is assumed.

## Reduction

The [quarter capacities](../../phase69/quarter/README.md) bound the two horizontal counts by 101 and 108. The two far ordinary six-cubes contribute at most 264, leaving at least 246 near ordinary edges. Thus a near $j$ count at most 37 forces equality in all these bounds and both far sheets have 132 edges. The prisms at fixed $j$ have 128 and 132 edges, respectively. The mixed-parity test reduces the five smaller prism counts to $(19,19,21,21,21)$ in some order.

We use two finite inputs. The [five-hole census](../split58/README.md) provides 13,625 isometry representatives in this case. The [six-cube atlas](../../phase64/census/atlas132.json.gz) provides all 122 classes at 132 edges and the 132 upper bound is inherited. A permutation and translation that normalize the smaller prism, including exchange of its sheets, act on the whole cube. Its designated direction is unique at 27. All labelled placements of the other prism with 24 designated edges are tried. No independent isometry fixing it or the far sheets is imposed. The ordinary quota at a coordinate is the sum of the two prism counts. [quotas.py](quotas.py) independently forms the intersection with the complements in 85 of ordered pairs of far spectra, and verifies that all six possible unordered quotas are in the enumeration. There are 282,240 compatible labelled high prisms per low representative.

## Compressing the near graph

There are 3,845,520,000 candidate pairs. A legal selection of 37 edges along $j$ gives 37 independent vertices in the intersection of the two prisms, on 64 sites. Conversely independence suffices for the squares crossing $j$. By König's theorem the matching number must be at most 27.

[emit.cpp](emit.cpp) groups smaller prisms by their actual holes and ordered column counts. A tree splits a group by the presence of an edge and retains both branches. At each node the common edges, intersected with the larger prism, give a subgraph of every possible conflict graph. A matching of size 28 excludes the entire node. At size 27, every unmatched site must be selected. Delete these sites and their neighbors and repeat on the remainder. This rule is valid recursively since the maximum independent size of the remainder is the former maximum minus the number of forced sites. If a full member has an edge joining two already forced sites it is impossible. If 37 sites are forced and no such conflict exists, the selection is unique. Otherwise exact singleton matching and this same forcing rule suffice.

The result is 13,314,058 admissible pairs. For fixed holes, quotas and high prism, merge compatible pairs by retaining only common low edges and common forced joins. Quotas always refer to the original graph. Every completion contains its group's partial graph. The grouping heuristic chooses how much to keep and cannot exclude a completion.

[feed.cpp](feed.cpp) checks the actual low intersection, ordered quotas, sites and absence of duplicates. Per-low pair counts for 20 distributed representatives agree with the earlier direct scan. [guard.cpp](guard.cpp) independently checks every tight member using reversed matching and alternating reachability. A vertex reachable from an exposed vertex by an even alternating path can itself be exposed by changing the matching along the path. Thus each retained site is mandatory for every 37-set of its full member. There are 2,427,020 tight groups with 13,158,856 members. Each fixes 25 to 37 joins.

## Slack and disjoint trees

The 12,586 other groups have 155,202 members. Their common conflict graphs have independence number $\alpha=38$ in 1,592 groups and $39$ in 10,994. Consider a matching of size $64-\alpha$. Grow disjoint trees from its unmatched vertices, adding only pairs of a new neighbor and its mate. The vertices at even depth in each tree $T$ form its marked set $P_T$. Every $v\in P_T$ can be left out of a perfect matching of $T\setminus\{v\}$ by changing the alternating path. The residual sites have a perfect matching. [forest.cpp](forest.cpp) directly verifies every one of these local perfect matchings, disjointness and the residual condition.

For an independent set $I$, each tree contributes at most $(|T|+1)/2$ sites. If $I$ misses any $v\in P_T$, it contributes at most $(|T|-1)/2$. The local capacities including the residual sum to $\alpha$. Assign whole trees to buckets. At most $\alpha-37$ buckets can have any marked site omitted by a 37-set. With three buckets when $\alpha=38$ and five when $\alpha=39$, leave exactly one or two buckets unrestricted and fix all the other marked sites. Allowing extra unrestricted buckets covers sets with fewer omissions. The resulting $3(1592)+10(10994)=114716$ partial graphs fix 18 to 26 joins apiece. [Buckets73.local37](../Buckets73.lean) formalizes the counting argument for a supplied forest. The concrete forests are checked natively.

## Opposite facet

For each partial graph, vary both far 132-edge sheets over all labelled placements with the complementary ordered quotas. Let $a,b$ be matching sizes of the near/far intersections at the two values of $h$. Since the 85 edges crossing $i$ occupy two banks of 64, $a+b\le43$. The far sheets intersect in a graph $K$ with matching number at most 27 since there must be 37 far heavy edges. Let $W$ be the sites with a near heavy edge left exposed by both initial matchings. At each such site at least one of the two crossing edges or far heavy edge must be omitted. These requirements are disjoint from both initial matchings and any matching of $K$ off $W$. Hence

$$a+b+|W|+\nu(K-W)\le192-85-37=70.$$

All matching edges and near heavy edges used in this test remain present in any completion. The middle counts below sum over partial graphs and can include repeated far pairs.

| Partial graphs | Number | $a+b\le43$ | Also $\nu(K)\le27$ | Pass joint test |
|---|---:|---:|---:|---:|
| Tight | 2,427,020 | 286,107,334 | 1,871,814 | 0 |
| Slack | 114,716 | 30,490,583 | 183,386 | 0 |

The [primary engine](bucket.py) uses greedy matchings and disjoint length-three augmentations to discard only sheets with certified excess cost. The column search begins with two thresholds summing to 42. Every pair of cost at most 43 has one cost at most its threshold. The second pass takes larger costs up to 43 minus the smallest available opposite cost. Sorting by cost skips only pairs above 43. In [prune.cu](prune.cu), a matched edge is replaced by two edges to free sites only after both free endpoints have been assigned without reuse. With the threshold already attained one available augmentation suffices.

The [second engine](alternate.py) changes the endpoint labelling, isometry enumeration, cost thresholds, matching order and [GPU lower bound](check.cu). When the initial choice of exposed vertices is insufficient, it tries translated matching orders on both shores. The two programs share the near inputs, the CUDA batch driver and the mathematical criterion. A [synthetic control](positive.json) has explicit allowed crossing and far heavy selections and returns $4,1,1$ with both engines. Its near-side squares are unconstrained, so it is not an eight-cube example.

## Verification boundary

[Odd58.fiveForces38](Odd58.lean) is the physical conditional theorem. Its external premises are Quarter69.UpperInputs, Mixed73.packingInput and Odd58.packingInput. The last refers to actual ordinary edges on both sides and designated near edges. It assumes neither the existence of 85 crossing edges nor of 37 far designated edges. The packing test supplies the obstruction before those edges are chosen. The six-cube atlas, prism census, selection and placement scans, and row-by-row packing existence remain outside Lean. The theorem's printed axioms are propext, Classical.choice, Lean.ofReduceBool and Quot.sound.

## Reproduction

Use Python 3.11+, a little-endian x86-64 Linux environment and G++ supporting C++20. The inherited physical data and their imports must be present. The default command checks six possible quotas, row ledger coverage and totals. The second command regenerates the near search, guards and forests in an empty temporary directory. The third adds both far computations. Compile the two CUDA kernels for your installed GPU architecture and provide the CUDA include directory if different from the default WSL installation.

~~~sh
python3 -B replay.py
python3 -B replay.py --geometry
nvcc -std=c++17 -ptx -arch=compute_86 prune.cu -o path.ptx
nvcc -std=c++17 -ptx -arch=compute_86 check.cu -o check.ptx
python3 -B replay.py --full --both --ptx "$PWD"
lean -j1 Odd58.lean
~~~

Omit the PTX option for the much slower CPU paths and increase the per-survey timeout with the cap option. The complete CPU-only run is unmeasured. Lean 4.19 requires the compiled Mixed73 dependency chain. For segmented runs the command arguments are in [replay.py](replay.py). Each [survey](survey.py) receipt includes the input digest and a digest of every global row index and its two exact intermediate counts, as little-endian unsigned 64-bit triples. Any surviving pair is separately listed. The compressed [forest ledger](bins.json.gz) gives the original row and range of child rows. Approximately 530 MiB of temporary data can be regenerated. GPU memory was not measured.

Both far computations finished all 20 segments. Every intermediate count agreed by row-indexed SHA-256, with zero surviving pairs in each segment of each run. The local [receipt](receipt.json) lists source hashes and timings. The clean geometry replay used 82.03 CPU seconds and 85.61 elapsed seconds. The GPU-assisted primary and alternative runs used 596.00 and 509.28 host CPU seconds respectively, with elapsed times of 596.32 and 511.82 seconds summed over their component runs. Peak measured host process memory was 340,780 KiB. These figures exclude pilots, the original geometric discovery run, separate compilation of the pairing engines and the control. During calibration one pairing in the first alternative segment needed a different choice of exposed vertices. The translated-order fallback was enabled for the entire alternative run. The positive control passed with and without GPU filtering.
