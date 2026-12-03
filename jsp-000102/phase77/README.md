# Weighted seven-cubes and partial exclusions for profile (88,85⁷)

**yicheng qiao · 3 December 2026** · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean source in one file](Standalone.lean)

**The unrestricted maximum remains 682 or 683.** All three potential counterexample profiles to the minimum-direction conjecture remain open. The [public upper bound](https://arxiv.org/abs/2611.27284v2) is external to Lean. [Versions and inspection time](sources.json) · [Replayed controls and original edge-list checks](../phase76/controls.json)

Give a seven-cube with $m$ edges and crossing set $T$ weight $4m+2|T|+e(T)-2h(T)$, where $e(T)$ counts all cube edges inside $T$ and $h(T)$ counts selected ones. Every class of 683-edge candidates modulo coordinate translations has a representative with weight **at least 1366 on the zero face of each axis**. Such a face needs at least two deletions to make all its squares odd even with unlimited additions. These results need no external extremal bounds. The weight alone does not exclude 683. We found a [298-edge face of weight 1366](MARKS.md) and proved that it cannot supply the high face of any 683-edge example.

## What Lean checks

| Paper | Lean names | Scope |
|---|---|---|
| 1 | `Merit77.cover`, `Reflect77.normalize` | Physical cube, all profiles, simultaneous translation |
| 2 | `Weight77.weighted`, `Peak77.oddScore` | Marked face identity and sharp integer threshold for exclusion |
| 3 | `Half77.Instance.rate`, `Half77.Instance.short`, `OneSide77.peak` | Single-face edit budget and lower bound |
| 4 | `Example77.reaches`, `Example77.optimum` | Weight 1366 and optimum 675 at **fixed marks**, using compiled evaluation |
| 5 | `Five77.fourAdditions`, `Five77.positive` | Three deletions imply at most four additions and positive total charge plus waste |
| 6 | `PairEdit77.numeric`, `PairEdit77.pair` | Arithmetic given the stitching inputs, and for the latter an earlier distance bound |
| 7 | `Facet77.frontier` | Explicit finite and geometric hypotheses, including the matching calculation. Inherits compiled evaluation. |

The [two-cut proof](five/PAIR.md) gives minimum total edit sums of 15, 16 or 17 according to the parity pattern of the six remaining column sizes. Together with Theorem 5 it implies **at most one axis** admits three deletions. [Second proof](five/GLUE.md) · [Historical inputs and limits](prior/). The full geometric argument and earlier distance certificates are outside the new Lean proof. The [stronger exclusion of four additions](five/FOUR.md) uses a short native enumeration. The [73-adjacent-pair bound](improve/) for the 40 heavy holes in A is on paper. `Pair77.profile` checks the pairwise inequality from aggregate cell data.

## Rebuild from a clean checkout

The shortest route is to copy only Standalone.lean into an empty directory and run `lean -j1 -DwarningAsError=true Standalone.lean` using Lean 4.19.0, commit 6caaee842e94. It imports only Std and prints the axioms of six main statements. All six list exactly `[propext, Classical.choice, Quot.sound]`. For all results, start here with the checkout of tag `q8-weighted-faces-v1`, using a previously nonexistent output directory.

~~~sh
python3 -B verify77.py
python3 -B main77.py --lean lean --receipt /tmp/one77.json
python3 -B ../phase76/build76.py /tmp/full77 --lean lean --receipt /tmp/log77.json
python3 -B ../phase76/last76.py /tmp/full77 --lean lean --receipt /tmp/log77.json
python3 -B last77.py /tmp/full77 --lean lean --receipt /tmp/log77.json
~~~

[Single-file log](lean-main.json) · [Modular log](lean-all.json) · [SHA-256 manifest](release-files.json). On Windows the single file used 61.438 CPU seconds and 59.197 elapsed seconds, peak 1,350,632 KiB. The 205 modules used 854.784 CPU seconds and 937.334 summed wall seconds, with a largest process of 4,767,824 KiB. The earlier Q8Directions.counterexample_profile and Q8Certificate.atLeast682/plus08_hasCycle are included. Only Theorems 4 and 7 in the paper trust Lean.ofReduceBool.

## Computational checks and unsolved cases

* [A model](decision77.py) with [budgets](decision.json). Label the heavy axis first by coordinate permutation. Reflect axes as in Theorem 1. Each horizontal position contributes one of 0, 1, 3, 4. Three Boolean gates encode its binary digits. Adders sum these and a comparator enforces the floor on each of the eight zero faces. All edge and square clauses come from the earlier [physical model](../phase56/decision-a/). There is no Hall, parity, template or catalogue restriction. The compiler is tested and remains outside Lean. Both solvers returned UNKNOWN after 80,000 conflicts requested each, using 6.811 CPU seconds and 140,164 KiB peak. No new full-profile runs for B or C.
* [A facet calculation](facet/) reduced the 48 sorted spectra at counts (51,247,38) to [14 remaining](facet/ledger.json). All three 6+7 split totals remain under consideration. The five sweeps used 745.67 CPU seconds with a local GPU. Its memory and compute time were not separately measured. Receipt replay does not repeat the sweeps.
* [All markings at high score](MARKS.md) use an integer tree and an independent coefficient audit. [A Hamming neighborhood](extend/) also excludes low scores near the seed. A 678-edge extension was found away from the initial markings. Its 83 crossings are optimal for those two particular faces.
* The earlier [3,521-type ledger](../phase59/) at D=53 was replayed via phase66/native.py. Its earlier exclusion is specific to A and the designated parameters. There is no new general Lean closure of D=53.

For the optional 14 Linux controls use ordinary Python with assertions enabled, a C++ compiler and the pinned packages. [Results](checks.json). The full matching sweep requires separate hardware and [instructions](facet/). Use a scratch checkout for optional certificate generation.

~~~sh
python3 -m pip install -r requirements.txt
python3 -B check77.py
python3 -B decision77.py --emit /tmp/weighted-cnf
python3 -B build_paper.py --output /tmp/paper77.pdf
~~~

The decision command verifies the CNF hash. Pass `--record` to rerun the bounded solve. The default tree checks require no optimization solver. No complete counterexample or global UNSAT certificate was obtained.
