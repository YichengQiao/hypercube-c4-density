# Two excluded facets and a sharp bound for four parallel additions

**yicheng qiao · 4 December 2026** · [Paper](paper.pdf) · [TeX](paper.tex) · [Standalone Lean proof](Standalone.lean)

The original question is **open**. We do not have a 683-edge graph or a proof of the proposed direction bound of 84. The [published 682–683 interval](https://arxiv.org/abs/2611.27284v2) has not narrowed. The upper bound is external to Lean. [Version and time log](sources.json) · [Pinned 682-edge example](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json)

## Results

1. In the direction profile $(88,85^7)$, cut along any axis of size 85. Neither facet can have counts **(38,40,41,41,42,44,51)** or **(38,40,41,42,42,43,51)**, with 51 on the distinguished axis. Given counts 38 and 40 on a 297-edge facet with 51 distinguished edges, the remaining four counts can only be (40,42,42,44) or (42,42,42,42). Both cases remain open. See [first computation](q4/), [second computation](q6/) and [two 674-edge physical controls](positive/). No assumption that a facet of this size or distribution must occur is justified.
2. If a free 683-edge graph has 57 squares of even occupancy, every axis participates in at least nine. The minimum can only be **9, 11 or 13**. This result has no profile restriction. See [flat cases](flat/) and [positive vertical cases](arms/check.json).
3. **Sharp mathematical bound.** Start with any all-odd 682-edge graph and delete at most seven edges. If a deletion is opposite four added edges on squares whose two transverse edges were originally present, a square-free result has at most **680 edges**. Our [edge lists](ring/witness.json) attain equality. The [mathematical proof](paper.pdf) needs no outside extremal bound, census or solver. The unconditional Lean witness is Witness88.attained.
4. For any 683-edge free graph obtained by seven deletions and eight additions from an all-odd 682-edge graph, the even-square count must be **57 or 59**. The exclusion of 61 uses result 3 and two complete [DRAT proofs](zero/), checked by drat-trim. It applies across all direction profiles. Other source sizes are outside the scope of this result.

## Proof map

| Paper | Lean name | What remains outside the Lean kernel |
|---|---|---|
| 1 | Atlas88.forbidden, Split88.two | Orbit coverage, earlier bounds, numerical chamber and rectangle decisions |
| 2 | Seven88.nine | Earlier distance and incidence inputs, preferred-column and four flat searches |
| 3 | Upper88.sharp, Witness88.attained | The paper derives the normalized degree, board and blocker inputs to the upper bound. The physical equality example has no such hypotheses. |
| 4 | Tiers88.optimal | Earlier defect floor, zero-cost classification and CNF translation, two DRAT replays |

The proof of result 3 uses Signed88.field, Signed88.both, Four88.radial, Budget88.reach and NoSpoke88.physical. The stored graph checked by Lean is compared to the independent ordinary edge list by [witness.py](ring/witness.py). Theorems 1, 2 and 4 are computer-assisted. The printed axioms alone do not describe a theorem's hypotheses.

[Clean modular build](lean-all.json) · [Standalone build and axioms](lean-main.json) · [File hashes](release-files.json) · [Public-copy replays](cold.json)

## Full model and controls

The [whole A model](whole88.py) retains 1,024 physical edge choices and 1,792 square prohibitions. It includes exact direction quotas, older facet inequalities and 20,160 ordered bans for the five full distributions on both sides of all seven ordinary axes. Its translation and equal-count transposition comparisons use an edge-order prefix. The lexicographically largest image of any feasible graph satisfies these comparisons. A shortest repair in the [switch model](decision88.py) can be transported along with the graph. The four-parallel ban is guarded by the seven-deletion count. [Three targeted controls](countercheck.py) check the active and inactive guard in isolation. The guard is for testing 683-edge targets and intentionally rejects our own 680-edge example.

The full model and both defect slices returned UNKNOWN with 100,000 conflicts per trial. The six $D=57$ and distance-fifteen trials, splitting on deletions 5,6,7 and heavy-axis switch parity, each returned UNKNOWN at 50,000 conflicts. [Whole instances](whole.json) · [Switch instances](decision.json). The files give formula hashes, actual counters and sizes. No whole-profile refutation has been produced. Three-dimensional controls exhaust all 4,096 physical edge choices. Separate historical checks replay the phase-53 ledger of 3,521 types, the 682-edge construction and the negative example with five squares. The [earlier exclusion of 53 even squares](../phase81/) uses additional material beyond that ledger.

## Reproduction

Use tag q8-parallel-bound-v1. Run from this folder with Lean 4.19.0 commit 6caaee842e94, standard library only. For numerical runs use Linux or WSL, Python 3.11+, GCC C++20 and x86-64 AVX2, BMI2 and POPCNT. The whole and switch models and the combined checks need [the pinned SAT environment](../phase80/README.md). DRAT verification alone only requires Python and a C compiler.

~~~sh
python3 -B verify88.py
python3 -B main88.py --lean lean --receipt /tmp/one88.json
python3 -B ../phase76/build76.py /tmp/full88 --lean lean --receipt /tmp/build88.json
for n in 76 77 78 79 80 81 82 83 84 85 86 87 88
do
    python3 -B ../phase$n/last$n.py /tmp/full88 --lean lean --receipt /tmp/build88.json || exit 1
done
python3 -B cold.py /tmp/controls88.json
python3 -B countercheck.py
python3 -B build_paper.py --output /tmp/note88.pdf
~~~

The modular build folder must initially be absent. For the isolated kernel check copy only Standalone.lean into an empty folder and run `lean -j1 -DwarningAsError=true Standalone.lean`. pdfLaTeX is required for the paper. To rerun the two SAT certificates alone use `python3 -B zero/test.py`. The explicit ring example uses `python3 -B ring/witness.py` and requires no solver.

The combined checks include attribution and sample controls, not a second full run. For the complete enumerations follow the linked [q4](q4/README.md), [q6](q6/README.md) and [flat](flat/README.md) instructions and run `python3 -B arms/replay.py`. This last command uses a fresh work directory. For two or three vertical edits a separate radial procedure using the same seven-dimensional seeds maps 404,291 candidates to checked patterns and rejects 637 by explicit switches. For one vertical edit every emitted chart was checked against the terminal lists, and the alternate placement generator was used only on a [sample](arms/sample.json) of 420,896 pre-cut placements. Our [positive branch control](arms/check.py) also repeats all seven roles that needed a second pass with the earlier scalar engine. The accelerated split parity test reproduced the original complete larger-vertical run.

## Resources and open branches

The two facet sweeps used 1,657 and 2,587 CPU seconds and each peaked below 1.84 GiB. The flat calculation used 2,698 CPU seconds and the positive one about 1,775 including their specified checks. The two compressed DRAT proofs total 9,760,990 bytes. The clean 357-module build used 1,390.14 CPU seconds, the separate 36-name build 285.11 seconds and 5.32 GiB peak. The 36 names have only standard axioms. Earlier uses of native evaluation are recorded in the full log. Time spent preparing additional tables, trying alternatives and repeating checks is outside these subtotals. No paid computing was used.

Four rows remain in the broader setting of a 297-edge facet with 51 distinguished edges and one ordinary count of 38. Rows 2 and 7 have [101,003 and 63,234](../phase87/even/far.json) opposite labels. Rows 8 and 9 have [161 and 91](../phase84/spectrum/REVERSE.md). These last two lack a count of 40, so the chamber bounds need re-examination. For the profile-independent repair problem the next targets are minimum nine at $D=57$ and the one-unit charge budget at $D=59$ for seven deletions.
