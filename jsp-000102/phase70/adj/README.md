# A twelve-hole side meeting a thirteen-hole side

Suppose a square-free eight-cube has one column of size 88 and seven of size 85. Call the first column heavy and count a missing heavy edge as one hole. Select two different ordinary coordinates and fix one side of each, with 12 and 13 holes respectively. **If the twelve-hole side has 246 ordinary edges, the two sides intersect in 4 or 5 holes.** The intersection 3 is impossible without the 246 hypothesis. Sides of size 247 or 248 with 12 holes could intersect in 6 here by the separate [balance result](../near/). No claim of existence in any of the retained cases is made.

## Rooms and budgets

Let \(D\) be the intersection with \(k\) holes, \(B\) the remaining part of the twelve-hole side, \(C\) the remaining part of the thirteen-hole side, \(A\) the room opposite \(D\). Their hole counts in this order are \(k,12-k,13-k,15+k\). Each room contains two ordinary five-cube sheets separated by the heavy axis. Also denote by \(A,B,C,D\) the numbers of selected edges in the five ordinary directions common to all four rooms. The sum is 425. The [four capacities](../../phase69/quarter/) for \(k=0,\ldots,12\) sum to the following values.

    416 419 423 426 429 428 427 424 421 416 407 398 389

Only 3 through 6 reach 425. The ordinary total in the twelve-hole side is at least 246 since its opposite comprises two six-cubes of at most 132 ordinary edges each, and the six columns together total 510.

## Three holes

The capacity sum 426 permits at most one edge of slack. The pair \(D,B\) is therefore \(95,109\), \(94,109\) or \(95,108\). The [previous sharp bound 40](../../phase69/overlap3/) applies in the first case, which requires at least 42 joins. Either other case needs at least 43 joins.

A slot consists of the two horizontal copies of a five-cube edge \(xy\). The slot in \(D\) has capacity \(1+H_x+H_y\), where \(H\) indicates a hole. Summing gives 95. A hole is full if all five incident slots have both their edges selected. Each nonfull hole requires a unit deficit. Indeed any incident slot with at most one edge costs at least the number of its incident holes. Hence at 94 at least two holes are full. At 95 all three are full and pairwise at distance at least three. Adjacent holes would cost one unit even on a double slot, and two full holes at distance two complete a square.

Call a site weak in \(B\) if it touches no doubled slot. At \(B=109\), the total with the 23 heavy edges is 132. The earlier atlas test gives at most one weak site. At \(B=108\), scan every marked size-23 direction of the [131-edge catalogue](../../phase64/census/). The 15,379 marked charts have 0, 1, 2, 3 weak sites with frequencies 8,889, 5,620, 857, 13 respectively. In none of the last 13 are all three distances at least three. Thus in either case at least one full hole of \(D\) meets a doubled slot of \(B\).

A join site has capacity one plus the number of holes there in \(D,B\), giving total 44. The common doubled slot has a hole of \(D\) at one end and at least one hole of \(B\) among its ends. Its endpoints therefore have combined capacity at least four. At most one join per sheet can occur on these two sites, losing at least two units. This contradicts the required 43.

## Six holes under the 246 hypothesis

The opposite side has 264 ordinary edges. Thus in each heavy sheet the joined pair \(AC\) is a 132-edge six-cube. As \(B,D\le104\), necessarily \(A+C\ge217\). Also \(A\le112\) and \(C\le107\), so \(C=105,106,107\) and both sheets of \(A\) have at least 54 edges. The heavy counts of \(A,C\) are 11,25.

If \(C=105\), then \(A=112\) and both its sheets have 56 edges. Across the 132-edge atlas, a signed split with a 56-edge sheet always has at least 52 in the other sheet. Thus \(C\)'s sheets have 52 and 53. The signed splits in question occur once and twelve times respectively. Fixing one and developing the other under the 3,840 five-cube isometries covers all 46,080 placements. None has an independent set of size 25 in the common graph of the two \(C\) sheets. The sites of the selected heavy edges would need such a set to avoid a square.

For \(C=106,107\), its total including the 25 heavy edges is 131 or 132. Normalize this room at each possible marked 25-edge direction in those two atlases. Extend each of its two five-cube sheets to an ordinary 132-edge six-cube on \(AC\) by the complete signed-split and relative isometry enumeration. Retain the join words \(U,V\) and both induced sheets of \(A\). Only 28 records reach \(A+C\ge217\). At sites of \(U\cap V\) outside the hole set of \(C\), a heavy edge in \(A\) would complete a square. On the remaining sites the intersection of the sheets of \(A\) must admit an independent set of size 11. This leaves four records.

The primary matching calculation is independently checked by branching on whether to select a site or discard it, with incidence masks derived at both endpoints and Gray traversal of all translations. The audit omits the primary quota test and reproduces all four records including both join words.

In each record \(A=111,C=107\). Subtracting the negative side's six column sizes from 85, the near join column has 39 and the five remaining columns in some order are either \(39,41,41,43,43\) or \(41,41,41,41,43\). Its two rooms have six holes each.

## Near-side exclusion

Specialize the [stage-69 cut and quota checks](../../phase69/middle/) to 246 ordinary edges and the two indicated spectra, with the designated 39 axis splitting the holes six–six. Each room has at least 103 edges. All 71,440 qualifying six-hole masks are developed on one side, and all 45 orbits are tried on the other. Allow all 35 different orders of the remaining five counts. The face capacities for all subsets of one to five ordinary directions give 78,284 records. Simultaneous quota splitting along each axis leaves 2,365, split 505 and 1,860. Permuting sites together with all quotas in six dimensions reduces these to 34 and 232 formula inputs. This last reduction need not preserve the designated cut because the refutations allow all ordinary edge choices.

Two SAT encodings allow both horizontal sheets to vary. On a slot with no endpoint holes the two copies cannot both be chosen. Count a loss when neither is chosen. Else charge one loss for each unchosen copy. In each direction the sum of losses equals the capacity of its slots minus its actual edge count. Forbid a complete ordinary square in either sheet. Integer upper bounds on losses then enforce at least the required number of edges. The first encoding uses edge-major variables and unary threshold trees. The second uses sheet-major variables and sequential counters.

## Other intersections

Optional data far4.json.gz and far5.json.gz retain respectively 6,676 and 445 labelled negative-side descriptions for further research. These lists include relaxed and possibly duplicate states. They do not settle those intersections. In each record the first twenty numbers encode the two sheets of \(A\) followed by those of \(C\), five 16-bit direction words per sheet. The last four encode \(C\)'s holes (zero means unspecified), \(U\cap V,U,V\). Both starting counts use the threshold \(A+C\ge217\) from \(B+D\le208\), raised to 218 for intersection four by the [38-join exclusion](../../phase69/matching/). The implementation develops both 132-graphs freely when \(C\) has fewer than 131 edges. In that case it branches over vertex covers of the common graph in \(C\), relaxing unassigned hole choices at a leaf.

## Reproduction

Use Linux or WSL, Python 3.10+, python-sat 1.9.dev25, an x86-64 BMI2 host, GCC/G++ and Lean 4.19.0. Run in this directory. The first five commands read existing evidence without replacing it.

    python3 -B weak.py
    python3 -B far.py
    python3 -B audit.py
    python3 -B project.py
    python3 -B prove.py
    python3 -B lean.py --lean /path/to/lean

The --all flag on far.py also reconstructs the optional 4 and 5 lists. The first five scripts accept --record to regenerate data. The Lean script accepts --emit DIR to reconstruct its modules and inputs for integration. External dependencies include the original proof/q6_recheck/drat-trim.c, phase61/shore/compact.py, phase63/localproof/LocalCaps63.lean, phase63/transfer/caps.txt, phase64/census/atlas{131,132}.json.gz, phase68/h11sat/, phase68/next12/labelled.py, phase68/joint/orbits.py and phase69/middle/.

The three-hole check used 0.328 CPU seconds, the six-hole far scan 2.390, the independent scan 2.566, and the near projections 2.641. The 266 first refutations used 143,681 conflicts. Discovery and independent C checking together cost 15.634 CPU seconds, with 3,213,114 compressed bytes. These costs are per recorded call and exclude pilots.

The second set of 266 proofs used 6,465,173 compressed bytes. Discovery, independent C translation, physical clause wiring and Lean verification in an empty staging directory took 139.094 CPU and 177.221 elapsed seconds. Peak Lean working set was 1,045,252 KiB. An earlier preparation attempt stopped at input 263 when its initial conflict request was insufficient, after slightly over 20 CPU seconds. The successful run increased the requested conflict budget and completed all inputs.

**Exact Lean boundary.** Holes68.Adj70.allFullUnsat excludes every assignment to the complete formulas. Holes68.Adj70.noPhysicalBoard also proves that for every recorded mask and column target, two arbitrary physical six-cube horizontal sheets cannot be square-free together with the fixed crossing column while meeting all six target counts. The checked clause wiring uses Holes68.Physical from Bridge68. The proofs depend on propext, Classical.choice, Lean.ofReduceBool and Quot.sound. The reduction from the full eight-cube to these 266 records, including the two finite geometric catalogues and the orientation reduction, remains a mathematical and native computational argument.
