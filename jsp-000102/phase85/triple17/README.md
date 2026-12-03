# Three crossings at distance 17 with no vertical edit

There is no square-free 683-edge eight-cube graph with 57 even squares, distance 17 to the fully odd labellings, minimum crossing count three and a nearest repair avoiding an axis attaining that count. Here crossing means that a square uses the specified axis. No direction-count profile is assumed.

## Geometry

Use the [copying argument](../../phase82/high/README.md). Each shore has odd-repair distance at least seven, since copying a repair of size $l$ costs at most $2l+3$. If a shore minimum is seven, use that shore's minimizer and its copy toggled on the three crossing slots. This gives a shortest word of sizes 7 and 10 with no vertical edit. If both minima are at least eight, the hypothesized horizontal word splits 8 and 9 and its eight-edge side is shortest. Thus we can always require that the smaller side is shortest within its own seven-cube. Its maximum degree is at most three. The other side has degree at most four from full-cube shortestness.

In either case the two horizontal words have symmetric difference three, hence intersection seven, and even-square counts summing to 54. For every even count from 0 through 54 on the smaller side, [geo.py](geo.py) chooses one side to place first. Its seed bank uses the [phase81 peeling rule](../../phase81/axis/), with the stricter degree cap only on the smaller side. Try every seven-element subset, followed by all combinations of outside slots to complete the other side. The residual parity-weight difference can change by at most six per remaining slot. The lifted eight-cube tests impose minimum crossing three, remove explicit shortening cuts and compare complete lists of transformed squares. The final [key](key.py) resolves all ties via the [physical isometry routine](../../phase82/mid/key.cpp). It need not preserve the distinguished axis, since the terminal checks use the whole parity pattern and retest the roles.

The nine nonempty groups give 102,148 words and 65,695 distinct isometry classes of square patterns. [audit.py](audit.py) reconstructs the actual 1,792-square incidence table and checks the split, intersection, three crossing squares, minimum and 57 defects in every emitted word. This checks the outputs, without independently proving completeness of the seed banks.

## Density tests

1. The [bounded spin calculation](../../phase82/radius/README.md) uses the necessary inequality $Z-O-\sum_x(d_x-5)(d_x-6)/2\ge1$. Every graph with a given defect pattern is a vertex switching of one representative, since square boundaries generate the cube cycle space. A full square incurs a penalty of 58, greater than the number of possible positive terms. Every summand of the vertex charge is nonnegative. Retaining a minimum over unspecified arms only relaxes the test. The worker maximizes the relaxed score by variable elimination, then explores the allowable gap to impose stronger charges. Width overflow, a reached node cap or an unexcluded leaf retains the row. Widths 18 and 20 with respective caps 160,000 and 330,000 reduce 65,695 to 5,943 to 862.
2. On those 862 classes the [seventeen-edit worker](../high17/roles.py) uses the [earlier private-square, signed field and star tests](../../phase82/high/README.md). The charge bound on each source bipartition side is $25-3r$ for $r$ deletions. The single-private exchange requires loss sum at least eight because the new free 683-edge graph has defect count $57-16+2(\ell_1+\ell_2)\ge57$. This uses the **phase84 universal defect floor** and the earlier size, transversal, empty-square and distance bounds. No new zero-loss or three-crossing exclusion enters this step. Of 1,541,101 roles, 2,915 remain on 101 classes after 15,562,113 nodes at depth limit 24.
3. Four [alternative plans](later.json) reduce the 101 classes to 21, 15, 10 and five. The remaining indices into the canonical representative list are 6270, 20937, 21105, 37973 and 55265. All 26 roles on those classes fail the [physical vertex-spin CNF](../../phase57/spins/physical.py) at radius zero. Glucose4 supplied [DRAT proofs](proofs.gz). Verification rebuilds all formulas and checks their hashes, roles and proofs with the C checker. No claim of an end-to-end Lean proof is made.

The compact worker takes advantage of invariance under simultaneous inversion of all spins. It stores half of each penalty table, retrieving the reflected entry when necessary. If the eliminated variable is the high bit, the two scores are mirror entries in the same half. Otherwise the second half of the output message is the reflection of the first. A [vectorized gather](../high17/packed.inc) reads the same indices as scalar bit extraction. Separate full-table and compact workers matched byte for byte on 128 first-pass and 64 second-pass sample rows.

## Reproduction

Run in this directory under Linux or WSL with Python 3.10+, GCC C++20, BMI2 and AVX2, and the project's earlier sources. The proof checker is at the project's proof/q6_recheck/drat-trim.c. PySAT is needed only to rediscover the proofs.

    python3 -B replay.py
    python3 -B replay.py --scalar
    python3 -B replay.py --last
    python3 -B replay.py --summary

The default regenerates all stages. The scalar option uses uncompressed penalty tables for every decision and still cross-checks the sample. The last-stage option regenerates geometry and checks all 26 DRAT proofs using the intermediate receipts. The summary checks the counts, index ranges, roles and proof hashes only.

The archived stages ran separately. The JSON receipts total 435.35 CPU seconds including the physical audit. Discovery and C verification took 1.09 and 2.92 CPU seconds respectively. The largest recorded child peak was 274,468 KiB. These sums exclude pilots, some compiler invocations and repeat checks. The last-stage option was repeated from an empty directory and passed. A complete second scalar sweep was not run.
