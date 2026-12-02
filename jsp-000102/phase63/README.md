# Translation periods in direction profile (88,85,85,85,85,85,85,85) of Q8

**yicheng qiao · 3 December 2026**  
[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Crossing-mask proof and certificates](transfer/README.md) · [Independent sharp five-cube check](global/AUDIT107.md)

If a square-free 683-edge graph has direction counts (88,85,85,85,85,85,85,85), the 40 missing positions on its 88-edge axis have **at most two independent translation periods**. On any fixed five light axes, a further explicit family of 69,910,896,214,056,960,000 labelled heavy crossing masks is excluded. A translate of weight one or two must change at least four positions of the mask. Throughout, the two horizontal seven-cube layers may differ arbitrarily. The full A case remains open; B and C await a decision on A. The current interval is 682–683. [Published upper bound, Zhou et al., v2 of 29 November 2026](https://arxiv.org/abs/2611.27284v2) · [Author archive v6](https://github.com/lisresearchgroup/math-rsi/tree/v6/plugins/hypercube-extremal/archive/q8-683)

## What was checked

| Result | Evidence and scope |
|---|---|
| Any counterexample to the 84-direction conjecture is A, B or C | Cold-rebuilt Lean `Q8Directions.counterexample_profile` uses the eight physical direction counts. The public 682-edge witness and a 683-edge one-square negative control were independently replayed on all 1,792 squares. [Sources](../phase56/formal/DirectionProfile.lean) · [Control details](../phase59/controls.json) |
| No A mask with three independent periods | All 2,619 mask orbits (51,590,448 labels) are exhausted. Native coverage, 2,610 parallel-face failures, eight signed integer contradictions, and one sharp five-cube test. [Coverage, transfer and Lean boundaries](transfer/README.md) · [End-to-end Lean theorem for the final Q8 chart](transfer/EXCEPTIONAL-LEAN.md) |
| Two-dimensional period space | Of 542,123 isometry classes after the short-period obstruction, 3,258 remain (476,403,200 labelled masks). Six fixed-heavy-mask problems also have complete physical-model refutations with both horizontal layers free. For fixed five axes, mixing 91,440 excluded five-cube masks independently across four cells rules out 69,910,896,214,056,960,000 labelled crossing masks, without a period hypothesis on Q7. [Open types and latest refutations](nextfaces/FINAL.md) · [Earlier integer certificates](rank2/DUAL.md) |
| Sharp local maximum of 106 | Two independent exhaustive procedures agree, with an attaining witness. There is a single physical local SAT formula for 107, with 160 edge variables and a separate compact refutation. [Independent computation](global/audit107.json) · [Local formal and propositional checks](localproof/README.md) |
| Three full vertices on one parity shore | Two degree spectra remain; if a degree-four vertex occurs, the three full vertices are pairwise at distance four. The Lean conclusion uses the published six-face affine inequality as an explicit input. [Theorems, original numerical input and logs](global/README.md) |
| 484 prescribed square syndromes | In the 53-defect, minimum-nine, 16+28 branch with (8,3) repairs, all recorded A-compatible types with mutual vertical distances (1,3,4) have individual full-formula Lean refutations. There are 470 new rows and 14 overlaps. The original 3,521 residual types from stage 53 had already been processed for profile A. [New geometric routing and replay](shore/README.md) · [Archived original ledger](../phase59/upstream/README.md) · [Earlier closure](../phase59/README.md) |
| Construction along an 85-edge axis | For the 72 new Q7 layers, all 5,308,416 spectrum-compatible placements of sizes 298+300 and 299+299 have been tested by exact matching. The best actual graphs in these two samples have 674 and 672 edges. All 28 choices of two unchanged direction columns in the 18-square control are excluded even with an arbitrary choice of the heavy direction. [Edge lists, verifier and search budget](layers/README.md) |

The global 1,024-edge, 1,792-square SAT decision retains all A graphs after permuting their distinguished heavy direction. Its previous inexpensive full runs and 68 branch trials returned UNKNOWN. The five-second physical run fixing the final periodic mask also returned UNKNOWN; local reasoning subsequently excluded that entire chart. A solver timeout did not contribute any exclusion. [Global encoding and symmetry argument](../phase56/decision-a/README.md) · [Prior unclosed branches](../phase62/README.md) · [Fixed-mask run](layers/chart2613.json)

## Clean reproduction

Use the complete repository checkout. Python 3.10+ and a C++20 compiler suffice for native evidence. The formal toolchain is Lean 4.19.0 with the bundled Std library. The root Lean build copies its locked local sources and both numeric tables to an empty temporary directory. The matrix and refutation drivers separately build their own temporary input trees.

```sh
cd jsp-000102/phase63
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r nextfaces/fullpilot/requirements.txt
python3 -B ../phase59/controls.py
python3 -B ../phase59/upstream/replay.py --core
python3 -B transfer/periods.py
python3 -B transfer/screen.py
python3 -B transfer/lean_data.py
python3 -B transfer/audit.py
python3 -B transfer/exceptional.py
python3 -B localproof/replay.py
python3 -B global/audit107.py
python3 -B layers/replay.py
python3 -B rank2/count.py
python3 -B rank2/front.py
python3 -B rank2/five.py --integer
python3 -B rank2/localcheck.py --all-cpp
python3 -B rank2/dual_check.py
python3 -B nextfaces/replay.py
python3 -B nextfaces/weighted_check.py
python3 -B nextfaces/fullpilot/verify.py --lean /absolute/path/to/lean-4.19.0/bin/lean
python3 -B nextfaces/union.py
python3 -B replay_lean.py --lean /absolute/path/to/lean-4.19.0/bin/lean --receipt /tmp/q8-period-lean.json
python3 -B transfer/replay_matrices.py --lean /absolute/path/to/lean-4.19.0/bin/lean
python3 -B localproof/bridge107.py --lean /absolute/path/to/lean-4.19.0/bin/lean
python3 -B transfer/exceptional_lean.py --lean /absolute/path/to/lean-4.19.0/bin/lean
python3 -B transfer/orbit_lean.py --lean /absolute/path/to/lean-4.19.0/bin/lean
(cd shore && python3 -B replay.py --workers 2 --lean /absolute/path/to/lean-4.19.0/bin/lean)
python3 -B build_paper.py --output /tmp/q8-periods.pdf
```

[Lean lock](lean-lock.json) · [Clean build and axiom log](lean-cold.json) · [Matrix certificates and axiom log](transfer/matrix-lean.json) · [484-row resource receipt](shore/result.json) · [Independent global Lean replay](global/README.md)

The 484-row suite used 737.52 CPU seconds for discovery, 201.77 for the independent C replay and 1,263.72 for the Lean verification pipeline. Peak measured memory for a process was 650,036 KiB. Its 22 compressed archives total 63,090,804 bytes. The independent five-cube proof with two controls took 2.46 CPU seconds including compilation. All runs used local hardware. The face bound in dimensions six and seven and the public eight-dimensional upper bound are upstream results. [Zhou et al., v2](https://arxiv.org/abs/2611.27284v2) · [Versioned upstream evidence and replay scope](../phase57/sources.json)

The remaining decision is whether any unrestricted A graph exists. The periodic-mask proof leaves period rank zero, one and two. A refutation of all of A would still leave B and C for the 84-direction conjecture. Even a proof of that conjecture would still leave direction distributions with a coordinate of size at most 84 for the full extremal problem.

The five-column 53-defect ledger has 3,627 open types in its (1,2,3) column. Scaling the measured 484-row cost linearly would give about 4.6 CPU-hours and 473 MB of compressed traces. Individual conflicts and trace lengths vary, so these are planning estimates. This release includes no claim from running that larger batch. The core structural Lean build, which includes earlier physical degree modules, took 141.27 CPU seconds and peaked at 4,882,313,216 bytes for one process.
