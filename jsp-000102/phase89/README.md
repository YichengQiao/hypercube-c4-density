# Distance seventeen and restrictions on the facets of profile A

**yicheng qiao · 4 December 2026 · [paper](paper.pdf) · [TeX](paper.tex)**

The maximum number of edges in a square-free eight-cube remains either 682 or 683. This release supplies necessary conditions for a counterexample. The conjecture that a free graph of size 683 has a direction of size at most 84 remains open.

| Result | Lean names | Evidence |
|---|---|---|
| Profile A, across an ordinary cut, excludes `[38,41,41,42,42,42,51]` and `[38,41,41,41,42,43,51]` with 51 on the distinguished axis | `Facet89.forbidden`, `Facet89.even` | [Facet tests](facet/), conditional on the inherited atlas and matching computations |
| A free graph of at least 683 edges omits at least eight edges of **every** all-odd graph of size 682 and adds at least nine | `Stable89.bound` | [Nine DRAT checks and inverse enumeration](optimal/), [independent physical replay](words/) and prior distance and defect bounds |
| A concrete list of seven deletions and eight additions fails at 683 for every all-odd source | `Word89.forbidden` | Lean kernel, including raw square counting |
| A free 683-edge graph at distance 15 from an all-odd 680-edge graph has 57, 59, 61 or 63 even squares | `Six89.allowed` | [Deletion pairs](six/), ten extra refutations, [independent physical replay](words/) and prior bounds |
| At 683 edges and 57 even squares the least directional incidence of even squares must be 13 | `Least89.thirteen` | [Flat nine](nine/), [positive nine](vertical/), [flat eleven](eleven/), [one vertical edit, small layers](lower11/), [remaining sizes](single11/), [two](pair11/), [three](prongs/) and [four](tree/) plus prior bounds |
| At this incidence floor any 15-edge repair uses at most three slots on some minimizing axis. The bound is two in profile A with an odd source quota on the distinguished axis | `Least89.upper`, `Least89.first` | Lean kernel on actual edge labelings, no freedom assumption or computational input |

The seven sorted incidence possibilities are given by `Excess89.spectrum`. Incidences count even squares. They differ from the directional **edge** counts in the [three-profile theorem](../phase56/formal/DirectionProfile.lean). A repair is a set of edges to toggle so that all squares contain an odd number of edges. The distance is its minimum size. Sources at distance 15 now have size 678 or 680 by the earlier bounds and `Stable89.bound`.

## Trust and priority

[Zhou et al., version 2](https://arxiv.org/abs/2611.27284v2) report the interval 682–683. Our [version check](sources.json) records UTC time and four repository heads. The public upper bound has no end-to-end Lean import here. The [controls](controls.json) replay the [existing 682-edge construction](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json), reject graphs with full squares and verify the 3,521-entry remainder of the original phase 53 ledger. That remainder describes the old stage only. The entire 53-defect case was subsequently excluded by [phase 81](../phase81/), using native computations. See the [earlier audit](../phase88/README.md) for the previous external and project inputs. None of the computations on odd sources require the *target* to be all-odd.

The finite inputs are hypotheses in the Lean declarations. In particular `Stable89.prior`, `Stable89.floor`, `Stable89.test`, `Six89.tested` and `Facet89.tests` are propositions. Inspect the type as well as the axiom list. Standard axioms alone do not discharge a hypothesis. The supplied DRAT files are checked in C. No DRAT proof of the global A problem and no witness of size 683 is supplied. Neither this finite problem nor these partial results settle the asymptotic density question.

## Clean builds and quick checks

Clone tag `q8-distance17-v1` and run from this directory. `lean-toolchain` fixes Lean 4.19.0, commit `6caaee842e94`, standard library only. The single file contains the 40 main axiom reports. The modular build also includes `Excess89` and `Single89`. Both logs record exact source hashes and process results. The historical modules retained for completeness have their own trust boundaries.

~~~sh
python3 -B check89.py
python3 -B main89.py --lean lean --receipt /tmp/main89.json
lean -j1 Standalone.lean
python3 -B build_paper.py --output /tmp/paper89.pdf
~~~

For the modular build use an absolute path to the selected Lean executable and a fresh directory. The inherited sequence starts with the phase 76 dependency builder, then adds the designated modules of each phase.

~~~sh
tool=$(elan which lean)
work=$(mktemp -d)
cd ..
python3 -B phase76/build76.py "$work/modules" --lean "$tool" --receipt "$work/build.json"
for i in $(seq 76 89); do
  python3 -B "phase$i/last$i.py" "$work/modules" --lean "$tool" --receipt "$work/build.json" || exit 1
done
cd phase89
~~~

Native runs used Ubuntu through WSL, Python 3.12.3, GCC 13.3.0 and x86-64 with AVX2, POPCNT and BMI2. Use [requirements.txt](requirements.txt) for the additional Python packages and a C compiler for DRAT. To repeat the inverse searches and both physical checks, run

~~~sh
python3 -B optimal/control.py
python3 -B optimal/verify.py
python3 -B six/replay.py
python3 -B words.py
python3 -B sixwords.py
python3 -B extra65.py
python3 -B ../phase66/native.py
~~~

See the individual directories for full placement and density commands. Ledger checks alone do not repeat their searches. All nine raw streams are published. The inherited pinned inputs are listed in [release-files.json](release-files.json). Use `check89.py --recursive` to include older manifests. The [single file](Standalone.lean), [single-build receipt](lean-main.json) and [modular receipt](lean-all.json) can be inspected without running a search.

## What remains and measured resources

The latest full A model (`fullA.py`) includes both new facet exclusions, the defect floor and the conditional incidence bound of thirteen. On the 1,024 physical edge variables the clauses impose all 1,792 square tests and the eight exact counts. A simultaneous coordinate permutation orders any A graph. Each added facet clause is included for every distinct permutation of the ordinary quotas and for both sides of the cut. See [the inherited SAT cuts](../phase88/README.md). These extra reductions use prior computations. The unrestricted model is preserved in [phase 56](../phase56/decision-a/). The 4,096 three-cube graphs control the counters and parities. No conclusion is based on a timeout.

The [full A log](fullA.json) records **UNKNOWN** after 250,000 conflicts. The CNF has 41,454 variables, 297,650 clauses and 14,607,046 bytes, with a pinned SHA-256. The run took 13.33 CPU seconds and 229,280 KiB peak RSS. It closed no whole-profile branch. Fourteen earlier tests in this phase also returned UNKNOWN. Three test all A, exactly 57 defects and at least 59. Four test the 57-defect cases by number of deletions (5 or 6) and distinguished-axis edit parity. Both sets were repeated with the stronger incidence bound. Run `python3 -B fullA.py --emit /tmp` to regenerate the CNF and compare the model hash. To repeat a bounded trial in a disposable copy, use `--record`. [Nine additional small pilots](rare/trial.json) on fixed placements also returned UNKNOWN. Those placements were subsequently rejected independently by overlapping five-cubes.

The remaining spectra on the specified 297-edge face are `[38,40,40,42,42,44,51]` and `[38,40,42,42,42,42,51]`. Neither the cut nor any of the specified counts in a facet is guaranteed. The next geometric decision at 57 defects can focus on minimum incidence 13 and on repairs using zero through three edges of a minimizing axis. This does not cover larger defect counts.

| Selected measured stages | CPU seconds |
|---|---:|
| Facet ledgers including capped retries | 2,710.71 |
| Minimum nine, flat and positive | 1,877.59 + 2,983.13 |
| Minimum eleven, flat | 649.63 |
| Minimum eleven, one through four vertical edits | 335.09 + 478.06 + 768.90 + 304.63 + 35.31 |
| Seven- and six-deletion cold replays | 104.27 + 121.54 |
| Modular and main Lean builds | 1,535.36 + 391.84 |
| Fifteen A pilots | 114.47 |

These measured stages account for about 3.45 CPU hours. They omit preparation, secondary audits, repeated executions and unsuccessful exploratory work. See the subdirectories for timing scope. In particular an initial flat-eleven placement program missed a state reset. An independent check exposed missing outputs. The affected cases were rerun and the two unchanged streams were checked byte-for-byte. Selected unaccelerated arm pilots stopped at 180, 160 and 190 seconds. These gave no exclusions. Peak Lean RSS in the single-file build was 4,134,220 KiB. The archived 19 compressed DRAT files total 3,254,789 bytes. No estimate of a complete A refutation size follows from the pilots. Neither paid computing nor prize applications were used.
