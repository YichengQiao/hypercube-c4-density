# First 80,000 five-incidence classes at distance seventeen

This checkpoint concerns square-free 683-edge subgraphs of $Q_8$ with 57 even-occupancy squares. Suppose that at least seventeen edge changes are needed to achieve odd occupancy everywhere, and that the smallest number of even squares through any direction is five. No directional edge profile is assumed.

The [phase 85 census](../../phase85/open17/README.md) covers the possible odd-repair defects by 247,496 representatives. Its first 246,924 representatives have seventeen edits. The remaining 572 have nineteen edits and are already individually excluded by the [radius calculation](../../phase85/radius/README.md). The input check binds the full decompressed census to the SHA-256 in [5.json](../../phase85/open17/5.json).

## Scope of the checkpoint

The eight consecutive blocks first00.json.gz through first07.json.gz cover indices $0,\ldots,79999$ in the original order. The field data stores one engine output per input. An unsuccessful plan is recorded as null. A search reaching its node limit fails the success test. Each block's tail gives absolute indices of all outcomes without an exclusion. **The open set after this checkpoint is the union of those tails and the whole interval $[80000,246924)$.** The fixture and the scalar checks do not imply a full five-incidence exclusion.

The [clipped spin price](../../phase85/fast17/README.md) is a relaxation covering every graph with the prescribed defect set. The graph would need an integer score of one. Negative saturation can only increase the computed upper bound, and clipping an elimination loss can only reduce the payment. The maximum possible positive reward is 57. We use a width limit of 19, node limit of 12,000, design 1, ordering 4 and the first fitting plan. An exclusion requires zero feasible leaves with strictly fewer than 12,000 visited nodes. The prior Lean clipping lemma concerns abstract arithmetic only. No end-to-end Lean result is claimed for this computation.

## Replay

Use Python 3.10+ and GCC C++20 on Linux or WSL, with AVX2, BMI2 and POPCNT. Keep the corresponding archived phase 85 workers and their dependencies. Run from this directory with a new output directory for the census.

```sh
python3 -B ../../phase85/open17/census.py /tmp/open5
python3 -B ../../phase85/open17/check.py /tmp/open5
python3 -B replay.py /tmp/open5
python3 -B replay.py /tmp/open5 --sample
```

With an existing verified census, omit the first two commands. The third recompiles the compressed worker in temporary storage and checks all records. The fourth recompiles the uncompressed scalar worker and checks each block at offsets 0, 401, 802 and so on. The option --scalar extends this comparison to all 80,000 rows. The option --ledger checks hashes, continuity, decision fields and the open set without rerunning any scores. A hash for each compressed block's plaintext, including the original timing fields, is in summary.json.

The measurements in run.txt refer to the initial price run with the existing native binary and verified census. The separate sample.txt records a fresh scalar compilation and comparison. The full scalar comparison and a second complete price run were not performed for this checkpoint.
