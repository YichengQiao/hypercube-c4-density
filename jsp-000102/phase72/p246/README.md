# Seven-cube facets with 52 designated and 246 ordinary edges

This census is for the 246+264 split of a hypothetical square-free eight-cube with direction counts $88,85,\ldots,85$. Cut along a direction of size 85. The near facet has 52 edges in the 88-edge direction, the far facet has 36, and the two far layers in the remaining six directions must each attain 132. We classify the **near facet in isolation**, keeping spectra compatible with two such far layers. We make no assertion that a near and far facet can be joined with 85 edges.

## Results and scope

| Object counted | Before the physical test | Feasible on the near facet |
|---|---:|---:|
| Sorted six-column spectra after the [all-odd exclusion](../far/README.md) | 30 | 26 |
| Missing-site masks up to six-cube isometry | 3,518 | 518 |
| Joint orbits of missing sites and ordered quotas | 33,552 | 1,828 |

The four additional impossible spectra are

$$
(38,40,40,42,43,43),\quad(38,40,41,41,43,43),\quad
(38,41,41,41,42,43),\quad(39,39,40,42,43,43).
$$

This further reduces the 76 admissible [far layer count signatures](../far/README.md) to 71. [result.json.gz](result.json.gz) gives all 1,828 feasible chart indices. Each has an actual witness, with possible surplus edges deleted.

For each of the 192 ordinary slots record the number of its two layer copies selected. This ternary word determines the six quotas. For the chosen orientation of each chart there are **990,297 distinct feasible ternary words of total 246**, indexed by chart. They comprise

* 15,003 on 516 masks supporting only 246 within their tested quota domains,
* 34,250 on the two remaining masks that are also undominated by any larger realizable word,
* 941,044 on those same two masks that are dominated coordinatewise by a larger realizable word.

These counts include repetitions under stabilizers of a chart. They are neither isometry-class counts of the ternary words nor counts of ordinary edge sets. Every coloring of the 49,253 undominated words is unextendible by adding an ordinary edge. Each dominated word has at least one extendible coloring. A dominated word can also have unextendible colorings.

## Geometric reduction

The [preceding parity argument](../far/README.md) supplies the 30 spectra and explains the prism price and integral split tests. The initial minimum axis has 38, 39 or 40 selected ordinary edges. On its two sides the five-column total must be at least 206. A side with at most three holes is impossible since $C(k)+C(12-k)\le204$ there. Among tied minimum directions choose one whose smaller side contains the fewest holes. Orient the cut with that side first. This is the only extra symmetry restriction in [scan246.py](scan246.py). The screen retains every relative position of the larger side and every ordering of the other five quotas. Sorting the six quotas transports the hole word by the same permutation. Only equal-count permutations and translations are then allowed.

| Minimum | Subset bounds | After choosing the most unbalanced minimum | Integral splits | Joint orbits |
|---:|---:|---:|---:|---:|
| 38 | 197,364 | 197,364 | 47,366 | 4,781 |
| 39 | 485,406 | 478,962 | 57,143 | 5,797 |
| 40 | 1,565,637 | 980,106 | 231,580 | 22,974 |

[group.cpp](group.cpp) canonically places a hole at zero and sorts axes by distance statistics of the other holes, trying every hole origin and every ordering of tied axes. Corresponding origins and orders remain available after any cube isometry. Comparing complete masks resolves all ties. [groups.json.gz](groups.json.gz) gives an explicit permutation and translation per chart. [groups.py](groups.py) checks these against the actual sites and moves the quotas with them. The largest grouped mask carries 275 quotas. This computation relies on the earlier complete dense atlases, prism prices and signed-permutation reduction. It is outside Lean.

## Refutations and ternary coverage

The [grouped formula](../../phase71/column/multiple.py) uses edge-major variables and the physical mixed-square constraints of the [earlier single-chart encoding](../../phase68/next12/labelled.py). There must be a selected quota gate. It bounds the six column losses by the capacities less the corresponding quotas. Thus every allowed graph dominating any tested quota extends to a satisfying assignment. If an assignment has surplus edges, they can be trimmed independently by column.

[decide.py](decide.py) first tested all 3,518 groups up to 20,000 conflicts, with 518 positive, 2,995 negative and five undetermined. The final five were refuted at a limit of 200,000. The two receipt files are `full.json.gz` and `tail.json.gz`.

A **trit blocker** excludes all graphs whose slot counts are no greater than those of a saved graph. To escape the blocker, a zero slot must become nonzero or a one slot must become double. The clause therefore contains both copy literals of every zero slot and the double-selection indicator of every one slot where doubling is legal. Each double indicator implies both copies. Setting these indicators to their actual truth values satisfies all implication clauses. Every escaping graph therefore extends to the formula with the blocker. After adding the blockers, a fresh static UNSAT test proves coverage by the downsets of the saved words.

Conversely, every smaller trit word in a saved downset is realizable by deleting the specified numbers of copies, as long as the desired quotas are obtained. Thus [final.py](final.py) expands each downset exactly using column deficits, deduplicates it and separates domination by a strictly larger word. For a fixed trit the remaining physical freedom is a two-coloring of singleton slots. Each horizontal square with no zero slot must see both singleton colors. A square with a zero slot needs no further condition. Double-slot legality is already fixed by the missing heavy sites.

[trits.py](trits.py) completed 512 grouped masks on the first pass and four more on a second pass. For masks 3110 and 3517, [balanced.py](balanced.py) handled all 78 candidate quotas individually. The first, second and third passes certified 54, 19 and five respectively. There are 66 nonempty quota charts on these two masks. Incomplete pass records are ignored in the final coverage check. The 516 completed groups use 15,003 parent graphs. The extra 78 quota tests use 34,608 graphs of total 246, 824 of total 247 and 1,192 of total 248. Some of their 246 words also occur under larger parents.

[final.py](final.py) independently reconstructs all 672 physical squares and checks every saved parent for legality and ordinary maximality. It also checks chart coverage and hashes the expanded special families. `assembled()` returns the groups, the 516 grouped parent lists and the 78 individual lists. Entries are hexadecimal 384-bit words, with slots in increasing order of lower endpoint and then axis. The low sheet bit precedes the high sheet bit. `ternary(w)` sums these two bits in each two-bit field. For an individual chart, `expand(words,quota)` takes integer parent words and returns the sets of undominated and dominated words.

## Coloring pilot

A fixed-seed sample without replacement of 400 of the 941,044 dominated words contains 28 with at least one unextendible physical coloring. For the other 372, all legal colorings admit another ordinary edge. Among the 28 particular unextendible graphs found, the minimum numbers of changed ordinary edges needed to attain at least 247 without reducing any column quota are

| Symmetric difference | 3 | 5 | 7 | 11 |
|---|---:|---:|---:|---:|
| Sampled graphs | 21 | 4 | 1 | 2 |

The holes stay fixed throughout. [color.py](color.py) tests maximality by requiring every absent ordinary edge to complete some square if added. Every witness literal for such a square implies selection of all its other ordinary edges. Squares missing a fixed heavy edge are omitted. A maximal coloring extends to the formula by setting the witness literals accordingly. [distance.py](distance.py) proves all 372 negative cases independently with static DRAT. It checks the 28 terminal graphs and their proposed improvements directly. Distance three is optimal by maximality. For the seven larger distances $r$, the program refutes a quota-dominating gain of one with at most $(r-3)/2$ deletions. Any larger gain could be trimmed to one by deleting new edges without a quota loss or increase in distance. These results concern the selected sample and the specific terminal graphs recovered. They do not assign a frequency or distance to the full set of colorings.

## Reproduction and cost

Run on Linux or WSL with Python 3, python-sat 1.9.dev25 including CaDiCaL 1.9.5, GCC, G++ with C++20, and BMI2. [sources.json](sources.json) pins the main inputs. [distance.json.gz](distance.json.gz) additionally pins the coloring pilot. [final.json](final.json) has the complete per-chart expansion statistics.

~~~sh
python3 -B replay.py --quick --stock
python3 -B replay.py
python3 -B color.py
python3 -B distance.py
~~~

The full replay regenerates the chart projection, checks the physical parent graphs, reconstructs the static formulas and regenerates all 3,594 refutations. It compares each DIMACS and DRAT fingerprint and runs an independent C checker. Add `--export /path/to/new-directory` to retain compressed formulas and proofs or `--stock` for the original checker allocation. The default reduces the initial buffer allocation in a temporary checker copy. **The archive contains the proof hashes and deterministic regeneration code. It omits the 978,106,262 bytes of raw main DRAT traces.** The largest trace was 44,737,367 bytes. The C checker processed each proof when generated. A [complete second C run](cold.json) took 301.516 CPU seconds and 305.341 elapsed seconds, with peak memory of 397,948 KiB.

The [companion Lean proof](lean/README.md) checks each of the 3,594 physical terminals. Its conclusion is domination by a saved ternary word, or impossibility when the list is empty. The initial enumeration reducing arbitrary graphs to those charts remains outside Lean. A [subsequent coloring census](../colorcheck/README.md) resolves all 941,044 dominated words and counts the 774,146 ordinary-maximal graphs up to cube isometry. The pilot's distance conclusions still apply only to its 28 particular graphs.

The two main decisions and five parent enumeration batches totalled 417.947 CPU seconds, including interrupted attempts. Initial projection and grouping took about 22 CPU seconds. Independent physical validation and expansion took 4.332 CPU seconds. The [quick stock replay](quick.json) regenerated seven refutations, one per batch, and verified the physical parents and chart transformations in 20.202 CPU seconds. It does not repeat the initial census or the other 3,587 refutations. The 400-word coloring pilot took 1.048 CPU seconds and its 379 C refutations took another 5.141 CPU seconds.
