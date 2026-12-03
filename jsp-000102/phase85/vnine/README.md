# Minimum incidence nine at 57 defects

This is a **partial** computational filter. Assume that a square-free 683-edge graph on the eight-cube has 57 even-occupancy squares, minimum directional incidence nine and distance at least 17 from all-odd edge labels. Every such graph has, up to cube isometry, a defect set represented by a row in tail.json.gz. This file gives zero-based indices into the words field of geometry.json.gz. Each word is a pair of the minimum incidence and an edit list using addresses $8x+i$, where $x$ has bit $i$ zero. A row remaining in the list has no existence guarantee.

The screen rejects 49,764 classes directly. Of the remaining classes, 23,158 exceed the width bound and 3,051 have positive coarse scores. The [individual price at larger radius](../radius/README.md) rejects the unique 19-edit representative, one of the positive-score cases. This leaves 26,208 classes for the subsequent search. The initial direct run took 433.130 CPU seconds across two consecutive batches. A scalar cross-check of 190 regularly spaced rows and a separate replay of the radius price for the 19-edit row took 4.791 CPU seconds. See first.txt and check.txt. No Lean proof is claimed.

## Geometric census

Apply the [high-incidence construction](../high17/README.md) at incidence nine. There are 76 necessary arithmetic rows. The required overlap between the lower repair and the adjusted upper repair is at least $(17-9)/2=4$. Matching three distinct anchors therefore covers every placement. The traversal checks the exact overlap and all eight incidence counts. No input about the degree or direction profile of the target is used. The 134,191 charts give 75,973 exact defect classes. All representatives except the last have length 17. The replay checks literal equality of the last with a representative in the radius ledger. The density calculation there priced all graphs of that syndrome, irrespective of their shortest distance.

## Direct scores

Use the same prefix reference and degree-charge relaxation as high17. The present screen only uses the first maximization. A return value at most zero proves that the physical score one is impossible. A missing plan, denoted by the singleton list [0], cannot count as a rejection. The decisions ledger records one ascending sequence of indices, the plan configuration and its results. The first two fields of a successful result are the score upper bound and width. Only an eight-field completed record with nonpositive bound confers an exclusion.

Every factor is unchanged by simultaneous complementation of all its variables. This remains true after adding factors and maximizing over a variable. The optimized routine constructs only the lower half of the sum table. If the eliminated bit is the highest bit, it compares each entry with its reflection in the lower half. Otherwise it maximizes over the bit in the lower half and reflects the output to obtain its upper half. The vectorized gather projects contiguous groups of sixteen masks to factor indices. The low four bits determine a shuffle, and the high bits determine the common starting offset. The bounds on signed sixteen-bit magnitudes are the same as for the radius calculation. No degree-refinement search is required here.

## Reproduction

Use Linux or WSL with Python 3.10+, GCC C++20 and x86-64 AVX2, BMI2 and POPCNT. Keep the dependencies listed for high17.

```sh
python3 -B replay.py
python3 -B replay.py --check-sample
```

The first command rebuilds the geometry and prices in a new directory. The initial geometric run reused the seven-cube seed bank and the native workers in high17. The first price run and the subsequent comparison with the standard worker are recorded separately. The --check-sample option compares every 401st result using complete, scalar-indexed bucket tables, checking the upper bound, width and every reported exclusion. Use --check for this comparison on every row. Neither that optional full comparison nor a second complete clean run is reported here. Other options are --ledger, --prices-only and --geometry-only.
