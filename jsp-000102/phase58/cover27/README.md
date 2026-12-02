# Replacing the four-edge transversal dependency on the final 27 rows

**All 27 physical square-syndrome orbits can be excluded independently of the four-edge transversal theorem.** The first, unchanged raw/corner formula has 26 UNSAT outcomes and one SAT outcome. The exception, row 2061, is excluded by a second physical formula with exactly the same variables and charged vertices. Both assertions, including the satisfying assignment for the original formula, have separate cold replays.

The first archive tests the 27 catalogue indices previously treated by a four-edge cover argument. Their numbering selects the batch. The new clauses use physical square parities and the target/union degree charges on all possible empty-face corners. [Mathematical derivation](SCOPE27.md) · [Original 27-row manifest](manifest.json)

The original raw/corner formula for row 2061 has a concrete model with 279 raw physical bits set to one. With these bits its two inequalities hold at target 683. The formula mentions 413 physical edge variables and evaluates degree charges at 73 vertices. Enumerating all coordinate squares whose four edge variables already occur gives 277 additional faces disjoint from the switch support $T$. Every such square must be odd in a target of this signature because switching to the all-odd source changes none of its sides. For each face, the eight forbidden even bit patterns give eight clauses. The earlier assignment violates 123 of these faces. Adding the resulting 2,216 clauses, without adding any variable or charging any additional vertex, gives a formula with 52,783 variables and 110,668 clauses. Its 8,349-conflict refutation passes an independent C checker. The standalone verifier also recovers the same 277 faces from opposite pairs of cube vertices. [Row-2061 refutation record](last2061.json) · [Certificate](2061-radius0.drat.gz)

## Consequence for the full catalogue

Profile A means direction counts $(88,85,85,85,85,85,85,85)$ up to permutation. The mixed certificate excludes this profile for **every one of the 3,521 rows** in the specified geometric catalogue. Its coverage is $2,961+1+183+349+26+1=3,521$. The dependencies are:

* The [phase-56 direction-parity theorem](../../phase56/profile/BatchCatalogue.lean) excludes A for 2,961 rows.
* The actual physical [row-401 theorem](../../phase57/physical/Chart401.lean) excludes one orbit at every direction profile.
* The [183 endpoint refutations](../../phase57/extension/README.md), [349 empty-face-corner refutations](../closure/BATCH.md), the 26 ordinary refutations here and the separate row-2061 refutation exclude the remaining 559 physical orbits at every direction profile.

The cold verifier canonically normalizes all 560 A-parity-compatible orbits and confirms pairwise disjointness of groups of sizes 27, 1, 183 and 349. The prior four-edge theorem is unnecessary for this chain. Native catalogue generation, the paper semantics of the Boolean formulas and the independently checked DRAT certificates remain dependencies. The full catalogue conclusion applies to the minimum-direction-nine, $D=53$, 15-switch, $16+28$ split with lower/upper repairs $(4,9)$ and the specified distance-two subcase. The existence of a 683-edge square-free graph in unrestricted $Q_8$ remains open.

## Costs and replay

* The original 27 jobs used a budget of 20,000 conflicts per formula and completed in 4,855–12,955 conflicts each. Discovery with first verification consumed 33.605 CPU seconds and 35.247 wall seconds. All 26 DRAT traces total 31,495,551 uncompressed bytes. The final isolated run, including the archive and source checks, took 12.802 CPU seconds and 13.491 wall seconds. [Cold receipt](cold.json)
* The row-2061 follow-up took 1.840 CPU seconds to discover and first verify; its standalone cold run took 1.144 CPU seconds. The proof comprises 973,220 uncompressed bytes and 246,021 compressed bytes. [Isolated receipt](last-isolated.json)

Both archives work after extraction into their own empty directories with `python3 -B verify.py` on Linux or WSL with Python 3.10+ and GCC. They include the C checker and its original license.

| Archive | Bytes | SHA-256 |
|---|---:|---|
| [Original 27 rows](cover27.zip) | 7,699,354 | `d62cfb70193c94f0cdf4551b25fe8a657c180e18a8742e08a69c175b52283f2b` |
| [Additional row 2061](last2061.zip) | 309,873 | `13934ff1d74f3aa229496bbf9908ffb23fa4cbcdf497f2c4532dd0993c0cc3b4` |

In the project tree run `python3 -B run.py` and `python3 -B bundle2061.py` from this directory. The first archive carries historical manifests to check the partition; their separate upstream proof archives are needed to replay those earlier refutations.
