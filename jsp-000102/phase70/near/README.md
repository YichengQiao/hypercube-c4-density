# Seven-cube balance at 52 designated and 247 horizontal edges

**Every square-free seven-cube with exactly 52 edges in a designated direction and at least 247 in the other six splits its twelve missing designated edges 6+6 along each ordinary direction.** This statement uses the physical projection bounds and six-cube census in [phase 69](../../phase69/middle/README.md). It needs no opposite seven-cube, periodicity or odd-square hypothesis. With more than 247 horizontal edges, delete any excess horizontal edges. The missing designated positions are unchanged.

The number 247 is sharp for this assertion. The earlier [298-edge witness](../../phase69/matching/near298.edges) has 52 designated and 246 horizontal edges. Its smaller half-counts of holes, in ordinary direction order, are 6,5,6,6,6,4. Thus both 4+8 and 5+7 are possible in an isolated seven-cube at 246.

## Consequence for profile A

Suppose two ordinary axes of an eight-cube of profile A each cut off a side with twelve missing heavy edges. Each such side has 52 heavy edges. The counts of the other six ordinary directions total 510 across opposite sides. The side opposite a twelve-hole side can have at most 264 in those directions, by its two six-cubes of capacity 132 each. Thus each near side has at least 246. The [two-cut result](../../phase69/quadrants/README.md) forces the intersection of their holes to have size 4 or 5. By the balance theorem, **both sides must have exactly 246 horizontal edges**. This part of the argument makes no claim about fitting two 246-edge sections together.

## Why the covering tables suffice

For a seven-cube with twelve missing designated positions H, an ordinary column has at most 32+12 edges. Two copies of an address edge can both be used only when it meets H. For a four-dimensional address cell with t holes, the [four-cube capacity table](../../phase63/transfer/caps.txt) bounds the ordinary contribution by 36+2t. Summing over four parallel cells gives 168 for any four columns. Across opposite five-dimensional address cells the corresponding maximum is 208. Indeed the [capacities](../../phase69/quarter/README.md) with t=0 through 12 are 80,85,90,95,100,101,104,107,108,109,110,111,112. Hence every ordinary column has at least 39 edges. The least is at most 41.

These scalar conditions give 21 sorted six-tuples. The older [scan](../../phase69/middle/scan.py) also enumerates tuples using the opposite side of a hypothetical A graph. It explicitly checks that its admissible tuples are exactly the unrestricted 21. No hypothesis of extendibility to A is needed. Cutting on a least axis leaves at least 206 edges on the other five, so the smaller hole count is 4,5 or 6. The scan takes one orbit representative for that half, all labelled opposite masks, and all orderings of the five remaining quotas. Parallel-face capacity screens leave 66,181 records. The integer quota check on each cut requires two directional vectors consistent with the actual side masks, cell capacities and complete high six-cube records. This leaves 8,724 necessary records. See the [upstream computation](../../phase69/middle/README.md) for proofs and replay.

## Full accounting

The earlier frontier omitted 5,159 records by transferring checked impossibilities. Of its 3,565 remaining records, 3,368 have an unbalanced cut. Sort the quotas and jointly permute the address axes. Enumerate every permutation of equal quotas and all 64 translations, taking a least mask in each orbit. This gives 254 new unbalanced charts. The physical edge-major formulas of `near.py` all have independently verified DRAT refutations. The other 197 records are treated in [balanced.py](../balanced.py).

The independent `audit.py` begins with all 8,724 published quota rows, without using the frontier. For each it verifies a signed isometry to an individual certified case or explicit positive witness. A transport consists of the six destination axes in source order and a six-bit translation. The checker applies it to every hole and every quota. It checks the destination exactly, including every skipped frontier row. This verifies the finite coverage over the quota table. The preceding extraction of that table from arbitrary graphs remains a separate dependency.

| Original quota rows | Earlier negative | New negative | New positive |
|---|---:|---:|---:|
| Unbalanced | 4,977 | 3,368 | 0 |
| Balanced | 182 | 82 | 115 |

The 720 distinct transport targets comprise 700 negative and 20 positive charts. There are 668 unbalanced negative charts. A chart specifies the hole mask and ordered column sizes. Positive chart counts do not enumerate graph isometry classes.

## Independent physical Lean checks

The second encoding indexes horizontal edges by axis, then by starting vertex, then by sheet offset. It records all 480 horizontal square constraints, the constraints from 192 heavy squares at the specified holes, and six loss counters for column lower bounds. At a base edge with two present heavy endpoints, at most one copy is allowed and losing both costs one. At all other base edges, each missing copy costs one. These lower bounds suffice because horizontal surplus may be trimmed.

Lean checks both the refutation and its physical interpretation. Every clause is decoded and matched against a valid rule for the named hole mask and six quotas. An actual square-free pair of layers satisfying the quotas would produce a Boolean assignment to the entire formula via `Holes68.Physical.graphToFormula`. Compact LRAT, including projection of the checked core, refutes that assignment. The batch checks use `native_decide`. Each generated `noPhysicalBoard` and `allFullUnsat` prints the axioms `propext`, `Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`.

| Physical theorem | Cases | Unbalanced | Data |
|---|---:|---:|---|
| `Holes68.Tight69.noPhysicalBoard` | 87 | 85 | [earlier module](../../phase69/terminal87/) |
| `Holes68.Previous70.noPhysicalBoard` | 350 | 329 | `old-drats.json.gz` |
| `Holes68.Near70.noPhysicalBoard` | 254 | 254 | `drats.json.gz` |
| `Holes68.Balanced70.noPhysicalBoard` | 9 | 0 | `balanced-drats.json.gz` |

The earlier and current negative cases therefore all have physical refutations. The finite list of targets and the signed transports can be checked independently in [Tables70.lean](../Tables70.lean). The case theorems themselves quantify over the cases in their enumerated lists. They do not generate the upstream 8,724 rows or prove the completeness of the six-cube atlas.

## Reproduction

From this directory on Linux or WSL, with Python 3.10+ and GCC, run

    python3 -B near.py
    python3 -B ../balanced.py
    python3 -B audit.py

These commands check the two current edge-major archives and every signed transport. The older eliminations can be rechecked by `python3 -B ../../phase69/middle/replay.py --full` with C++20 and BMI2. Check the independent physical refutations with python-sat 1.9.dev25 and Lean 4.19.0, commit 6caaee842e94.

    python3 -B prove.py --lean /path/to/lean
    python3 -B prove.py --balanced --lean /path/to/lean
    python3 -B prove.py --old --lean /path/to/lean

For a static project, replace the Lean argument with `--render --export /new/directory`. This checks the C certificates and source digests, writes a module order, and omits compilation. With Lean installed, `--bundle /new/file.zip` saves the expanded project after verification. The three source groups use distinct module names. The old and balanced payload filenames have prefixes. If combining these with phase 69's unprefixed data, store that earlier group in a separate source directory. The optional `--discover` regenerates proofs with CaDiCaL 1.9.5. `--record` replaces an existing receipt.

Discovery with C checks took 13.841 CPU seconds for the 254 edge-major charts. The signed transport generator took 1.683 CPU seconds. The read-only transport check including the 21 spectra, the four-dimensional prices and the sharpness example took 0.494 CPU seconds. See the three `*all.json` receipts for the second encodings' exact clause, proof, compact LRAT and generated source digests. The verification timings below include C proof conversion and sequential single-thread Lean invocations.

| Cases | Discovery CPU s | Verification CPU s | Verification wall s | Peak Lean KiB |
|---:|---:|---:|---:|---:|
| 254 | 4.358 | 123.488 | 155.252 | 682,176 |
| 9 | 1.713 | 13.348 | 16.303 | 683,620 |
| 350 | 4.694 | 159.687 | 207.107 | 681,256 |

These runs compiled 613 new physical proofs. The 87 earlier physical proofs are inherited. The positive witnesses are checked separately. The 298-edge sharpness test independently bounds the number of common neighbors of any two distinct vertices by one.

