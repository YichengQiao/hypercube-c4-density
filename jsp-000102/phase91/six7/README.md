# Radius six for the even spectrum with four 42 columns

Assume a square-free graph of profile A on the eight-cube has an ordinary-normal facet with counts \((38,40,42,42,42,42,51)\). The last axis is distinguished. Its opposite has counts \((47,45,43,43,43,43,37)\) in exactly the same frame. We test the case where the opposite is at edge-edit distance six from all-odd labellings. All-odd means each coordinate square has an odd number of selected edges.

**Result.** All 384 distance-six labels are excluded. Together with phase 90, the opposite distance is 0, 2 or 4, so by the preceding shore projection argument at least seven even squares use the cut axis. This calculation leaves 62,824 opposite labels at these smaller distances, before any additional tests. It does not exclude the spectrum.

## Coverage and computation

The [previous census](../../phase90/even/README.md) gives 384 labels at distance six, up to cube isometries preserving this ordered spectrum. The two six-cube sheets of the opposite both have size 132. The inherited census lists the sheet pairs and **all** choices of 37 distinguished edges up to the appropriate stabilizers. [groups.py](groups.py) checks the input digests against the preceding receipts, reconstructs the unique closest odd word using the previous repair formula, and groups by exact equality in the given frame. There are 52 such words. Even groups with the same closest word can have small common edge sets.

For each group, [parts.py](parts.py) tries all remaining seeds in turn, extending the set of labels greedily while their intersection contains at least 298 of the 301 edges in each. Remove the best set and repeat. Subdivide sets with more than four labels to fit the four-label worker. The result is a partition into 147 groups. No label is discarded because of the clustering. [inputs.py](inputs.py) checks uniqueness, sizes and the seven directional counts. Each opposite is a 448-bit unsigned integer, with 64 bits per direction in ascending order and the direction bit deleted from the address of each edge.

We reuse the [phase 88 chamber decision](../../phase88/q4/README.md), setting the five within-chamber quotas to \((42,42,42,42,51)\). In a near facet cut along the 38 and 40 directions, chamber hole counts are in \(\{2,3,4\}\) by the [inherited geometric reduction](../../phase82/forty/TIGHT.md). The four hole counts sum to 13. The bound \(36+2h\) on ordinary edges in each chamber gives total deficit two from the required 168. With the two link totals 38 and 40, the chamber quota arrays are the same 29,064 as in the preceding calculation at index 7. No parity assumption is imposed on the near facet.

To fit 85 outer joins, at most 43 sites can be omitted. In each chamber the matching size in the overlap of the near and far graphs is a lower bound on the necessary omissions. We price each *original* far label, and retain the union of surviving arrays in each group. During the physical trial, the maximum of the matching count against the common graph and the minimum original price is a valid lower bound. We only use compulsory sites from this matching at equality, with no unused omission budget. Rectangles using common far edges are present under every label. If the relaxed test succeeds, the worker retries with each eligible original label separately. Reaching a limit retains the array. The execution records are native, conditional on the preceding catalogues, projections and matching/placement routines.

|Stage|Count|
|---|---:|
|Distinct opposite chamber words up to symmetry|589|
|Original label and quota array after scalar price|2,094,409|
|After tight-neighbor screen|1,055,037|
|Distinct group and quota array|527,322|

There were 527,322 exclusions in 147 completed subprocesses and no unresolved or capped rows. The placement workers counted 3,720,908,401 steps. Generating and screening the arrays took 162.54 CPU seconds. The three placement invocations took 57.86, 258.56 and 253.49 CPU seconds including setup. The total was about 732.45 local CPU seconds. Peak placement subprocess memory was 1,037,828 KiB. The recorded subprocess subtotal of 542.85 seconds in [summary.json](summary.json) excludes wrapper setup and compilation.

As a secondary control, [scalar.py](scalar.py) separately tests each original label of group 124 with the earlier scalar engine without the group-intersection relaxation or the subsequent vector and path refinements. It shares the preliminary screens, chamber banks and basic placement logic. All four passed in 17.27 CPU seconds. The receipt [scalar.json](scalar.json) binds the scalar source and four input and decision hashes. Run this control with `python3 -B scalar.py`.

## Replay

Under Linux or WSL, with the earlier project phases available, run from this directory.

    python3 -B status.py
    python3 -B run7.py --summary

The first command checks archived coverage by explicit union of the retained label indices and reconstructs [summary.json](summary.json). The second regenerates the physical labels and partition, the aggregate outer-price rows and the worker input/source hashes. Both trust the prior execution logs. Full local replay with Python 3 and an x86-64 C++20 compiler with AVX2 and BMI2 uses the following commands.

    python3 -B inputs.py
    python3 -B run7.py --screen
    python3 -B run7.py --plans
    python3 -B run7.py

The last command can be split between two workers by passing --part 0 and --part 1. Each native worker allows 2,350 MiB of address space. These commands are read-only and use fresh temporary build directories. Upstream extremal six-cube completeness and prior chamber tables remain inherited inputs. The new enumeration has no Lean proof.
