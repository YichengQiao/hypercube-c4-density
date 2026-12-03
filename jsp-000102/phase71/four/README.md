# Adjacent twelve- and thirteen-hole sides with four common holes

## Result and inputs

In a square-free subgraph of the eight-cube with one 88-edge column and seven 85-edge columns, suppose two distinct ordinary coordinates specify sides containing respectively 12 and 13 missing edges of the 88-edge column. Suppose there are four missing edges in their intersection, and the twelve-hole side has 246 ordinary edges. Its column across the thirteen-hole cut must have **42 edges** by the computations here. The other possible counts 39, 40 and 41 are excluded. This directory makes no exclusion at 42.

We use the five- and six-cube bounds 56 and 132, the [131/132 atlas](../../phase64/census/), the [38 exclusion](../../phase69/matching/), the [pointed cut capacities and quota bounds](../../phase69/middle/), and the [negative-side enumeration](../../phase70/adj/) with its 6,676 records in far4.json.gz. Only the branch with 98 or 99 edges in the four-hole room invokes the separate [thirteen-hole upper bound](../column/) of 248 ordinary edges. These prior results are inputs. The scripts below check the new reductions by physical enumeration and C verification of 2,786 DRAT refutations. No end-to-end Lean theorem is claimed here.

## Replay

In this directory on Linux or WSL, use Python 3.10+, python-sat 1.9.dev25, GCC and G++ with C++20 and x86 BMI2. The recorded ordering used GNU libstdc++ 13.3. Do not use Python optimization or disable C++ assertions. Retain the project layout, including the upstream inputs just listed, phase63/transfer/caps.txt, phase68/cuts/isolated, phase68/joint/orbits.py, phase68/next12/labelled.py and the author's checker at project-root/proof/q6_recheck/drat-trim.c. Replay uses a temporary directory, without editing any proofs.

```sh
python3 -B replay.py
```

The two optional invocations `python3 -B replay.py geometry` and `python3 -B replay.py drat` together perform the same checks. The first reconstructs the projections onto hole positions and direction quotas, and redoes every geometric matching argument using archived model lists. The second regenerates each blocked formula, verifies its SHA-256 and runs drat-trim on the archived refutation. It also checks the actual square-free physical graphs in the 39 and 41 lists. For 40, completeness of the projected lists suffices. The terminal formulas are reconstructed from the twenty boards returned by geometry40.py. For optional rediscovery in a *copy*, use `--record` with the individual commands in replay.py, inserting `python3 -B barm.py 0 20 --record` before block.py. An interrupted or budget-exhausted search cannot supply a proof.

## Rooms and projections

Call the intersection D, the rest of the twelve-hole side B, the rest of the thirteen-hole side C and the opposite room A. They have 4, 8, 9 and 19 holes respectively. Each has two five-cube sheets separated by the heavy coordinate. Write lowercase letters for the total edge counts in the five common ordinary directions in these rooms. They sum to 425. Write p for the selected joins BD. Then b+d=246−p, a+c=179+p, and AC has 85−p joins. The AC ordinary total is 264, so both its six-cube sheets are extremal. The CD ordinary total is at least 246 by the same six-cube bound on AB. We have a≤112, c≤109, b≤108 and d≤100. Thus 38≤p≤42. The prior 38 exclusion applies to this exact four-plus-eight split.

The far table gives all possibilities up to a common five-cube isometry and exchange of the heavy sheets. Each row contains twenty 16-bit edge words (A0,A1,C0,C1), the C hole word (zero if unspecified), the intersection of the two AC joining masks, and the masks themselves. A five-cube edge is indexed by deleting its direction bit from either endpoint. A designated heavy-edge set is independent in the shared horizontal graph of the two sheets. An AC site joined in both sheets cannot carry both heavy edges. All uses of these restrictions allow every possible choice still unspecified in the far table.

The ordinary BD quotas follow by subtraction from 85. scan71.py specializes the inherited cut and quota tests to 246, changing both summed thresholds to 10·246 and 5·246. It uses all orders of the five quotas and the indicated four-plus-eight split. orbits71.py only identifies positions by genuine five-cube isometries preserving the normalized four-hole mask and transporting the quotas. No axis with a distinct quota is silently exchanged.

| p | Quota rows | Representatives |
|---:|---:|---:|
| 39 | 1,288 | 48 |
| 40 | 55,566 | 1,931 |
| 41 | 22,171 | 787 |
| 42 | 19,022 | 1,404 |

The inherited labelled.encode allocates all 384 ordinary bits on BD. A slot meeting a hole can carry two edges. Every other slot permits one and has a loss marker forced when both copies are absent. Summing losses limits the deficit in each column, imposing lower bounds that include the exact quotas. Setting markers to actual deficits and unary tree thresholds to actual partial sums extends every admissible physical assignment. The remaining clauses forbid ordinary squares. To certify a list, add one disjunction negating each listed physical assignment, then refute the resulting formula. Blocking only the 160 B bits certifies coverage of B even if some elements of the list are unnecessary.

## Columns 39 and 41

models.py enumerates all 384-bit physical assignments, checks each directly, and verifies a refutation after blocking the list. There are 216 assignments for 39 and 1,208 for 41. Each case uses 20 applicable far records, developing to 28 and 218 choices respectively after assigning all heavy edges. glue.cpp checks all quota-compatible alignments by permutations, translations and heavy-sheet exchanges. The selected joins must be independent in the common graph of the two seven-cubes. A matching of 44 disjoint common edges suffices, since then at most 128−44=84 joins are possible. All 368,640 and 67,416,064 placements pass that obstruction. Early exits use actual disjoint edges.

## Column 40

Here a+c=219 and b+d=206. The 1,931 blocked-formula checks in block.py cover 9,608 B projections. For d=100, 99 and 98 the respective counts are 9,396, 4 and 208. The complete geometric algorithm is geometry40.py. Its receipt contains SHA-256 digests of the intermediate streams, branch sizes and the exact final inputs.

### The saturated room, d=100

Each ordinary slot xy in D admits at most 1+H(x)+H(y) copies, with H its hole indicator. These bounds sum to 100. Equality excludes adjacent holes and doubles every incident slot. Two distance-two holes would force a whole square in each sheet. Thus all holes are separated by at least three steps. The other slots carry one copy each, and each ordinary direction contributes 20. There are 120 separated hole sets. exact.cpp checks that each can be mapped to {0,15,22,25}. d100.py develops the 11,104 legal sheet colourings there.

For the 693 possible C graphs, coarse.cpp first bounds CD by the sum of site capacities 32+9+4=45. Whenever a D hole touches a slot doubled in C, that slot is doubled in both rooms. The two endpoint sites have summed capacity at least four (C must have a hole there), yet can accommodate at most two joins, one per sheet. These losses use disjoint sites for distinct D holes. Another test uses a matching on common mandatory edges. Altogether 7,079 pairs of C graphs and D hole sets remain.

For any fixed D, a matching of size m in the six-dimensional common graph of D and C bounds the CD ordinary total by 164+c−m. In exact.cpp the common intersection of all D graphs in each search subtree gives a valid matching lower bound. Normalization to the canonical four-hole set transports both sheets and all heavy sites; every retained placement is mapped back to its far index. This leaves 322,451 placements. Their upper slacks z=c−82−m over 246 are 0, 1, 2 with counts 320,126, 1,138, 1,187.

If the actual CD total is 246, AB has 264 ordinary edges. arm132.cpp places two extremal six-cubes over the prescribed A sheets. Each A sheet has at least 54 edges since a≥110. The 47,265,479 pairs fall to 8,494 by the B quotas, then three by the heavy-site tests. zero.cpp tests all compatible D placements, including those with positive upper slack. All 841 B-heavy-set tests have a common matching too large to allow 40 BD joins.

If the actual CD total exceeds 246, retain the largest z for each far record and C,D hole placement. This gives 162 records. pos.cpp examines all 7,005,600 relative placements of B projections with compatible D holes and quotas. The matching on A and B must have size at most a+z−94 since AB requires at least 264−z ordinary edges. Mandatory heavy edges give a quick matching test before checking all allowed A assignments. Two alignments remain. Try both 247 and 248 for each in the final formulas.

### The unsaturated room, d=98 or 99

The external CD upper bound 248 implies AB≥262. In each heavy sheet the AB extension permits at most the sum of the two sheet sizes plus 32 minus the common matching size. Each sheet needs at least 130 by the upper bound 132 on its opposite. minor.cpp evaluates this necessary condition for 189,118,464 quota-respecting relative placements. All 20,552 survivors have summed upper bound 262, hence CD has exactly 248.

Let D* contain the fixed heavy edges and both horizontal copies incident to any hole. At most 100−d of these copies can be missing by the same sum of slot deficits, including slots that meet two holes. A matching of size m on D* and C loses at most 100−d edges when restricted to D. Thus CD≤164+c−m and m≤c−84 is necessary. minor2.cpp checks this and the common AB matching bound a+b−198 across 69,716 heavy assignments. There are 320 survivors and only sixteen distinct boards after forgetting A's heavy positions.

### Final twenty boards

final.py allows any D sheet edges and all BD, CD and AB joins, subject to lower bounds from the known counts. It enforces the BD and CD site capacities, horizontal squares within D and across the three joins, and squares around the four rooms at every selected AC join. It drops A's heavy constraints. Each genuine extension satisfies this relaxation using actual losses and extends the sequential counters by prefix sums. All twenty formulas were refuted by Glucose4 with at most 264 conflicts and checked independently by drat-trim.

## Measured cost

The per-file CPU counters include child processes and generally stop before archive compression. Their sums in seconds are 7.732 for scans and orbits, 69.883 for full models and blocking, 16.305 for B projections, 108.372 for B blocking, 6.674 for the two full joins, 32.586 for the column-40 geometry and 1.351 for the last twenty proofs. They exclude exploratory reruns and do not measure a single cold replay. The compressed model and proof records occupy 41,686,532 bytes, excluding the B projection list of 116,927 bytes and geometric inputs. All work used local CPU. The archived computational reductions require the stated mathematical inputs and trusted native code.

