# The twenty 247-edge charts in Lean

The clean build generates two theorems about arbitrary physical layers in each supplied chart.

* **P247.covered** proves that every square-free pair of horizontal layers meeting the listed directional lower bounds is contained in a listed word.
* **P247.split** proves that when the two layer sizes sum to 247, their sizes are 123 and 124, in either order.

A chart fixes the missing positions of the prescribed column and the ordered lower bounds for the six other columns. No assumptions on the square parities of the two input layers are needed. The reduction of the full problem to these twenty feasible charts is inherited from [phase 70](../../../phase70/near/). Verification that each listed word is a maximal physical filling, the count of isometry classes and the classification by square parity remain in the [independent native checks](../README.md).

## Rechecking

From this directory under Linux or WSL, set LEAN to the absolute path to Lean 4.19.0 and run

    python3 -B build.py --lean "$LEAN"

The script uses Python's standard library, GCC, the project copy of proof/q6_recheck/drat-trim.c, the existing twenty chart files, their Python generator, and the previously published project modules from phases 61, 63, 68, 70 and 71. It needs no SAT solver. For Windows Lean under WSL it calls python.exe for process accounting. It checks the source hashes and the hash of the ordered input manifest against [P247.json](P247.json). To export the complete sources and LRATs without compiling, use

    python3 -B build.py --export /new/directory

Set LEAN_PATH to that directory and compile each module in modules.txt in order with lean -j1 -o NAME.olean NAME.lean. The generated P247.lean imports the batch checks.

## Meaning of the packets

The low and high layers each have 192 slots. The Lean word packs the low slots first, then the high slots. Within a layer each direction occupies 32 bits indexed by the other five address coordinates. The original chart file uses endpoint order with the layers interleaved. The build converts the words and preserves the original formula and proof order. For each reindexed word W, the new clause requires at least one selected edge outside W. [Down72.outside](Down72.lean) shows that failure of containment supplies such an edge. The executable check compares every core clause with its physical interpretation, including the positive clauses for all 7,808 listed words. The ordinary clauses use the existing loss-counter semantics of ColumnGroup71. LRAT unsatisfiability thus proves containment. Independently, each listed word is checked to contain at most 124 edges on either sheet. Containment gives the same upper limits for the input graph, yielding the split.

The two final theorems report propext, Classical.choice, Lean.ofReduceBool and Quot.sound. Native evaluation is used for the finite checks. The [empty-directory run](P247.json) took 48.434 CPU seconds and 57.602 elapsed seconds, including verification and conversion of the existing DRATs to LRATs. Its largest individual Lean working set was 719,416 KiB. The regenerated LRAT text totals 81,268,764 bytes. No second copy of the traces is needed in the release.
