# Three simultaneous cuts of the eight-cube

**yicheng qiao · 4 December 2026** · [Paper](paper.pdf) · [TeX](paper.tex) · [Versioned sources](sources.json)

The extremal interval remains $[682,683]$. No complete decision on profile A, on the minimum-column claim or on the 683-edge question is asserted. The [published upper bound](https://arxiv.org/abs/2611.27284v2) remains external to Lean.

## Results and verification boundaries

Let $d_i$ count the least edge toggles needed for odd parity on both faces normal to $i$, and $\tau$ the least for the entire cube. Odd parity is the **target of a repair**, never a restriction on the input graph.

* [Sharp three-cut bound](triangle/README.md). For any Boolean labelling, any three distinct cut distances sum to at least $\min(2\tau,33)$. The paper proves the geometry. Threshold78.three and Gauge78 prove the numerical implication and edge prices. Threshold78.Counts records the assumptions. The general geometric implication remains outside Lean. Using the [earlier computer-assisted distance bound](../phase77/prior/39.md) of 15 for a 683-edge square-free graph gives 30 on each triple and 80 across all eight cuts.
* [Sharpness example](triangle/witness.json). Witness78.freeWitness, upper, lower and cuts prove square-freeness, 665 edges and exact distances 17, 11, 11, 11. Explicit upper repairs meet the lower bounds from four separate edge-disjoint square packings. Pack78.checked proves the covering argument. The input tests trust Lean.ofReduceBool. [Independent replay](triangle/verify.py).
* [Physical-edge proof](Standalone.lean). Triple78.three gives 29 assuming the distance bound 15. Twin78.pair gives the parity-sensitive pair bound of the paper. Twin78.light gives 16 on two light axes of A under the same distance assumption. Unique78.close gives a full repair within 12 edits if two distinct cuts can each repair with three deletions. Unique78.unique therefore requires the weaker prior distance bound 13. The Lean terms for these statements include the geometric argument. Neither prior distance bound is proved here.
* [Partial profile A exclusion](facet/README.md). Five more count tuples fail on a specified face, leaving nine. Facet78.threeOdd requires the catalogue and matching exclusions, which remain external. The CPU cross-check samples one subset per tuple. [Additional corner inequalities](search/README.md) include scalar Lean lemmas only.

## Rebuild from a clean checkout


The shortest route is to copy only Standalone.lean into an empty directory and run `lean -j1 -DwarningAsError=true Standalone.lean` using Lean 4.19.0, commit 6caaee842e94. It imports only Std and prints the axioms of six main statements. All six list exactly `[propext, Classical.choice, Quot.sound]`. For all results, start here with the checkout of tag `q8-three-cuts-v1`, using a previously nonexistent output directory.

~~~sh
python3 -B verify78.py
python3 -B main78.py --lean lean --receipt /tmp/one78.json
python3 -B ../phase76/build76.py /tmp/full78 --lean lean --receipt /tmp/log78.json
python3 -B ../phase76/last76.py /tmp/full78 --lean lean --receipt /tmp/log78.json
python3 -B ../phase77/last77.py /tmp/full78 --lean lean --receipt /tmp/log78.json
python3 -B last78.py /tmp/full78 --lean lean --receipt /tmp/log78.json
~~~


[Single-file log](lean-main.json) · [Modular log and axiom lists](lean-all.json) · [SHA-256 inventory](release-files.json). Windows timings for the successful invocations were 95.516 CPU seconds for the single file and 871.440 CPU seconds across 235 modules (965.656 summed elapsed seconds, largest process 4,767,804 KiB). Development retries are excluded. The build includes Q8Directions.counterexample_profile, Q8Certificate.atLeast682 and Q8Certificate.plus08_hasCycle.

On Linux with Python 3.12, g++ and pdfLaTeX, use a virtual environment and the pinned requirements.

~~~sh
python3 -m pip install -r requirements.txt
python3 -B check78.py /tmp/check78.json
python3 -B build_paper.py --output /tmp/paper78.pdf
~~~

The [eight controls](checks.json) include the earlier 682-edge and four-cycle checks, the D=53 ledger, the new witness and SAT input hashes. For the historical minimum 9, shores 16 and 28, parameters (9,2) and distance 2, see the [3,521-type replay](../phase59/). The earlier exclusion concerns A only. Replaying inventories does not repeat the GPU search or supply a general Lean closing theorem for D=53. Matching cost was 368.40 CPU seconds plus 21.52 for host controls, peak process RSS 1,229,532 KiB. GPU time and memory were not separately logged.

## Residual SAT tests

[Unrestricted profile A](../phase77/decision77.py) uses actual edge variables, a negative clause per square and eight exact column sums. Permuting coordinates realizes any ordering of equal columns. The weighted-face normalization uses independent bit reflections (Reflect77.normalize). Those earlier runs returned UNKNOWN.

[New model](branches78.py) tests only the face with heavy count 51, ordinary total 247 and one ordinary count 38. Put the heavy, cut and 38 axes at 0, 1, 2. Sort the remaining five by a coordinate permutation. Reflect axis 1 to put the face at zero, axis 2 for the heavy split 26+25, axis 0 for the opposite ordinary split 131+132. These adjustments preserve the preceding decisions. Reflections on axes 3 through 7 preserve all pinned counts and can put the larger weighted faces at zero. The remainder after the crossing term is at least 1366−170=1196. The restrictions on counts and prism splits rely on the earlier external reduction. No ordering of vertices within a fixed column is imposed. The quantification is over every physical assignment realizing a pinned case, without a Hall or parity restriction.

The [27 runs](branches.json) used CaDiCaL195 with a 12,000-conflict limit each. All returned UNKNOWN. The shared CNF has 25,142 variables and 159,940 clauses before case units. Total 16.257 CPU seconds, 103,272 KiB peak. No UNSAT certificate was produced. To rerun in a disposable checkout use `python3 -B branches78.py --record`. Without the flag the script compares the CNF digest and all units with the receipt. B and C remain open.
