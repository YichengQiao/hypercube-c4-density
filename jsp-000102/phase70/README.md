# Excluding two twelve-hole sides in profile (88,85⁷) of the eight-cube

**yicheng qiao** · 3 December 2026 · [Research paper](paper.pdf) · [LaTeX](paper.tex) · [Lean source and LRAT archive](lean-source.tar.xz)

A hypothetical square-free 683-edge eight-cube with direction counts 88 and seven 85s has 40 missing edges along the 88-edge direction. **At most one of the other directions splits those 40 positions into 12 and 28.** For at least six directions, each side has 13 to 27. The prior result allowed two such directions. The two remaining searches, with zero or one, both return UNKNOWN. The eight-cube maximum and the assertion that every 683-edge graph has a direction of size at most 84 remain open.

In a square-free seven-cube with a 52-edge column, **247 ordinary edges force every cut of its twelve missing positions to split them six and six**. At 246 there is a counterexample. At exactly 247 there are 11 realizable spectra and 20 inequivalent pairs consisting of a marked hole mask and an ordinary quota vector. These pairs have two underlying mask shapes. Each pair can admit multiple graphs. Of the two spectra open in the [preceding audit](../phase69/middle/), (40,40,41,41,42,43) is excluded and (40,41,41,41,42,42) is realized.

## Proof and trust boundaries

| Paper claim | Lean statements | External inputs |
|---|---|---|
| 1. Uniqueness of the light axis in the labelled eight-cube | `Paper70.atMostOne`, `Paper70.exactNear` | The five arguments below. The 13–27 corollary uses the [prior 12–28 bound](../phase68/). |
| 2. Sharp seven-cube threshold | `Tables70.mapped`, `Proof70.rawBalanced`, `Sharp70.unbalanced246` | Horizontal thinning, extraction into one of the 8,724 rows, and isometric transport of the physical sheets. |
| 3. Realizable masks and quotas | `Proof70.complete`, `Proof70.classify`, `Tables70.witnesses` | Same coverage. Independent generator walk for the orbit counts in [verify.py](verify.py). |

The five input propositions in [Paper70.lean](Paper70.lean) are ordinary theorem hypotheses. They remain to be derived within Lean from the definitions of the cube.

1. `Quarter69.UpperInputs` supplies the five-cube ceiling 56, six-cube ceiling 132, maximum column 25 in a six-cube of size at least 131, and ordinary ceiling 101 with five designated holes.
2. `Interface69.markedCover` covers marked extremal six-cubes with a 23-edge column. The earlier `Paper69.twoTwelves` uses this and the preceding inputs to restrict the intersection to four or five holes.
3. `Paper70.NearCoverage` extracts a trimmed seven-cube and admits its inverse signed coordinate changes. Lean checks the 8,724 specified maps to 720 masks with quotas. All 700 negative targets have physical counter and LRAT proofs. All 20 positive targets have edge lists and incident-vertex words. [Seven-cube reduction](near/README.md) · [Edges and nine further refutations](balanced.json.gz)
4. `Paper70.FourCoverage` extracts one of the 23 local configurations. Two native computations give identical lists of 60 labelled triples, and the quotient maps are checked on actual endpoints. This reduction uses the earlier [38-edge exclusion](../phase69/matching/). `Physical70.noCompletion` excludes ALL assignments of the physical bits with the required counts and absent squares. [Four-hole computation](four/README.md)
5. `Paper70.FiveCoverage` extracts one of 41 marked configurations. `Opposite70.bound` proves a bound of 10 on its remaining heavy edges, while 11 are required. Two native computations reconstruct the configurations. [Five-hole computation](deg/README.md)

The coverage assertions, including completeness of the high six-cube [census](../phase64/censuscheck/), have native and written proofs. The result is computer-assisted with a conditional Lean theorem. The LRAT clauses in the two local SAT reductions have checked physical semantics. In particular [Slots70.lean](Slots70.lean) derives the unit costs and forbidden patterns for all possible slot bits, [Charges70.lean](Charges70.lean) proves the prefix-counter translation, and [Physical70.lean](Physical70.lean) takes square tests and raw slot counts. For the column supply 20 and join supply 44, the extraction uses the partition of 32 addresses by each set of 16 parallel edges and the sizes of the two hole masks.

~~~text
'Paper70.atMostOne' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'Sharp70.unbalanced246' depends on axioms: [propext]
~~~

`Lean.ofReduceBool` records reliance on compiled Boolean evaluation. The hypotheses above are visible in the theorem type. No placeholder axiom is used. [Full clean build and axiom log](lean-clean.json)

## Clean reproduction

Clone the public tree at tag `q8-unique-twelve-v1` and work in `jsp-000102/phase70`. The archive contains the 115 main modules and their data. [Sharp70.lean](Sharp70.lean) is supplied beside it. The cold build uses Python 3.10+ and Lean 4.19.0 at commit `6caaee842e94`, its bundled libraries and no mathlib. It starts in a new directory, uses one Lean thread, sets the import path to that directory and treats warnings as errors.

~~~sh
python3 -B verify.py
python3 -B build.py lean-source.tar.xz --work /tmp/q8-70-new --lean /path/to/lean --receipt /tmp/q8-70-build.json
~~~

For the native stages use Linux or WSL, x86-64 with BMI2, GCC/G++ with C++20 support and the pinned packages below. The clean Lean run itself requires neither GCC nor an installed SAT solver. The archive SHA-256 is `c6e5a00523afb12ab67b86888f8bd1b24b4dad40d171ab13f2520abf483caf66`.

~~~sh
python3 -m venv /tmp/q8-70-python
. /tmp/q8-70-python/bin/activate
python3 -m pip install -r requirements.txt
python3 -B replay.py --full --receipt /tmp/q8-70-native.json
python3 -B build.py --stage /tmp/q8-70-rebuilt.tar.xz
cmp lean-source.tar.xz /tmp/q8-70-rebuilt.tar.xz
python3 -B build_paper.py --output /tmp/q8-70.pdf
~~~

The source reassembler converts the saved proofs to LRAT, checks the regenerated inputs, gives the 87 previously checked cases a separate filename prefix and emits a deterministic tar archive. The native replay reads the older atlas and price tables. It reruns the six mask and quota screens, the matching proof and legacy controls, geometric audits and positive and negative checks. The earlier [phase 69 instructions](../phase69/README.md) include the 682-edge witness, the 3,521-type restricted ledger and the reference upper bound. The whole cited upper bound 683 is still external to Lean. [Source versions and review time](sources.json) · [Zhou et al.](https://arxiv.org/abs/2611.27284v2)

## Search and measured costs

Reassembling all 4,460 archived files from the public tree took 103.52 CPU seconds and 117.57 seconds elapsed. The regenerated archive matched the SHA-256 above. Building the PDF requires pdfLaTeX.

The model in [decision.py](decision.py) partitions A into no twelve-hole side or exactly one. In the second case a signed light permutation moves it to bit 1 with value 0. When both halves of the marked column have capacities 52 and 36, the heavy total 88 enforces both equalities. Each other half has capacity 51. The earlier 1,024 physical variables, 1,792 square clauses, column equalities and valid lower-dimensional bounds remain in force. Actual threshold values satisfy the added totalizer implications. The two formulas have 21,704 and 21,690 variables. Both CaDiCaL 1.9.5 and Glucose 4 returned UNKNOWN in each case at 55,000 requested conflicts. The count constraints cover arbitrary square-free graphs of A up to isometry. Profiles B and C are deferred. [SHA-256 and solver statistics](decision.json)

The clean main build used 457.890 CPU seconds and the separately compiled sharpness example a further 0.781. The script now builds all 116 in sequence. Peak single-process working set was 1,570,072 KiB. The source and certificate archive occupies 19,474,720 bytes. The 18 native jobs took 240.116 CPU seconds and the four solver trials took 9.390. These costs exclude development and repeated runs, including an earlier 109-module build of 435.468 CPU seconds and the individual 613-case builds of 296.523 CPU seconds. Some short trials were untimed. All work was on local hardware. [Native log](native.json) · [File manifest](release-files.json)
