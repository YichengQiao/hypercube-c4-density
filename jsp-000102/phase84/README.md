# At least 57 even squares and a forbidden facet split in profile A

**yicheng qiao** · 4 December 2026 · [paper PDF](paper.pdf) · [LaTeX](paper.tex)

**Computer-assisted result.** A square-free 683-edge graph in the eight-cube, if one exists, has at least 57 coordinate squares with even occupancy. The previous floor was 55. No profile restriction enters the new floor. The exact edge maximum remains 682 or 683. Neither the [public upper bound](https://arxiv.org/abs/2611.27284v2) nor the entire threshold computation has been imported as a Lean proof. Latest [source revisions](../phase83/sources.json) and the [original 682-edge witness](../../verification/q8_odd_square_682.json) are pinned through the earlier releases.

In profile A, with directional counts (88,85,85,85,85,85,85,85), consider an ordinary seven-face with 51 heavy and 246 ordinary edges. A 38-edge column in that face divides its 13 missing heavy edges into 5+8 or 6+7. An entirely even spectrum requires 6+7 by [phase 83](../phase83/README.md). Nine spectra with a 38 remain open. A separate census obtained 1,021 isometry classes of the opposite face for seven of these nine spectra.

## Theorems and limitations

| Paper | Lean full names | Status |
|---|---|---|
| 1 | Lower84.fiftySeven | Conditional on the floor of 55, the previous radius/branch results at 55, and four new vertical and descent premises. The large calculations do not discharge these premises inside Lean. |
| 2 | Lower84.bounds, Lower84.empty | Physical repair bounds. Strong induction excludes all flat rows if each is refuted or transfers to a strictly smaller row. |
| 3 | Split84.sides | Conditional on stated physical bounds and four groups of new matching checks. Imports Lean.ofReduceBool. |
| 4 | Reverse84.three, Reverse84.two | Conditional on the distance floor and an actual facet repair of the indicated cost. The facet census is external. |

The smaller auxiliary results include Arms84.pack, Nine84.pack, Nine84.classify, Nine84.square, One84.pack, One84.someFirst and CopyThree84.coverage. The mathematical proofs justify their slot, incidence and normalization inputs. The core and [direction-profile classification](../phase56/formal/DirectionProfile.lean) use at most propext, Classical.choice and Quot.sound. The three-profile reduction Q8Directions.counterexample_profile uses only propext and Quot.sound. An axiom list does not display theorem hypotheses.

## Branch coverage and computational evidence

At D=55 the previous result forces repair distance 15 and minimum directional incidence 7 or 9. A preferred repair minimizes edits along a chosen minimizing direction among all shortest repairs. Incidence counts even squares, independently of the number of selected edges in that direction. Each of the following tests admits every profile.

| Minimum incidence | Required cases | Terminal entries | Deletion roles |
|---|---|---:|---:|
| 7 | [positive vertical](v7/README.md), [flat shorter lengths 4–5](flat/README.md), [flat 6–7](rest/README.md) | 3,404,422 | 315,382,977 |
| 9 | [at least two vertical](v9/README.md), [one vertical](one9/README.md), [any minimum-axis shore repair of size 3](nine/README.md), [remaining flat](flat9/README.md) | 3,463,462 | 272,123,711 |

All recorded tails are empty after the second passes. These are counts of records, with possible multiplicities across domains. With zero vertical edits try the shortest side splits first. The three-edge-shore exclusion is independent of flat9. All transfers to a smaller split preserve the graph or transport it by isometry. The same physical syndrome can use any word of minimum length that repairs it.

The native density worker imposes necessary conditions on which edits delete an edge from the odd source and which add one. Each deletion must be the sole deletion on at least two distinct full union squares. Otherwise restoring it and deleting one addition gives a nearer square-free graph of size 683, contradicting the universal distance floor. Further propagation uses full-square, degree and empty-square charges. See the [earlier proof](../phase80/connected/README.md) and the branch reports. The previous positive-loss result applies to every shortest word, including after tied cut switches. Native catalogue completeness, symmetry and propagation arguments are part of the reproducibility package. Hashes identify data and code, without proving the logic of the programs.

Independent reconstruction of the selected words and their defect patterns covers **all** 6,225,481 root-table entries in flat, rest and flat9. Full alternative generation is available for some other branches. Certain positive-vertical cases and the comparison of two density workers were checked on samples. The [three-edge calculation](nine/README.md) was performed in blocks with a separate cold check of all seed hashes. No single cold replay of that entire sweep is claimed.

Selected local timings from the corresponding logs are 6,988 CPU seconds for flat, rest and flat9 including generation, density and independent audits. Other timed stages include about 1,021 CPU seconds at positive vertical cost for seven, 306 and 1,043 at nine, and 1,145 for the three-edge density sweep. These measurements have different setup and replay coverage. The separate [facet calculation](spectrum/README.md) used 359.85 CPU seconds including host work during 5.67 elapsed seconds of GPU tests. All four opposite runs were replayed on the CPU. The [reverse census](spectrum/REVERSE.md) took about 3.55 CPU seconds. No paid computation was used.

## Full-profile decision and construction

[decision84.py](decision84.py) adds necessary facet conditions to the [base physical A model and symmetry rule](../phase80/WHOLE.md). It counts every zero-side seven-face, bounding both sides by 304. On ordinary cuts the heavy count is 37 to 51 on both sides. At 51 the ordinary counts are at least 38. For side total 297 a count of 38 forces all other counts at least 40, with at most two equal to 40. The one-side guards use the complementary totals 598, 88 and 85. The restrictions are symmetric in the two sides and all ordinary axes. Thus no separate pivot normalization is needed. The earlier mathematical and finite inputs for these rules are the seven-cube bound and [phases 72](../phase72/README.md), [74](../phase74/README.md), [81](../phase81/README.md) and [83](../phase83/README.md). The three-cube checks exercise the facet counters, without the dimension-specific column restrictions.

[Four pilots](decision.json) with 34,334 variables returned UNKNOWN. They tested A with no defect floor, with D≥57, with D=57 and with D≥59. All use the facet inputs. The last two split the second by oddness. The requested budget was 120,000 conflicts each. Total 29.95 CPU seconds, peak 163,296 KiB. No full refutation or meaningful proof-size forecast follows. Three fixed-opposite pilots also returned UNKNOWN.

The [walk](walk/walk.py) starts from the previous matching search. Whole-column replacements optimize independent sets in the two layers, allowing intermediate loss and column-count changes. The 24,000 trials gave 10,850 distinct labelled pairs. Of those, 791 had 598 horizontal edges and 165 also had the required profile for A. The best of these had 84 possible joins. The maximum total was 682. This is a sample with no catalogue membership test. A 683-edge witness would be written immediately for separate verification. No such witness was found.

## Reproduction

Start in this folder of tag q8-defect57-v1. The toolchain is Lean 4.19.0 commit 6caaee842e94 with the standard library only. For the single-file route, copy Standalone.lean alone into an empty folder and run `lean -j1 -DwarningAsError=true Standalone.lean`. For the full route, the build directory must initially be absent.

~~~sh
python3 -B verify84.py
python3 -B main84.py --lean lean --receipt /tmp/one84.json
python3 -B ../phase76/build76.py /tmp/full84 --lean lean --receipt /tmp/log84.json
for n in 76 77 78 79 80 81 82 83 84
do
  python3 -B ../phase$n/last$n.py /tmp/full84 --lean lean --receipt /tmp/log84.json || exit 1
done
~~~

[Core log and axioms](lean-main.json) · [Full modular log](lean-all.json) · [SHA-256 manifest](release-files.json) · [Short controls](checks.json)

Linux or WSL, Python 3.11+, GCC C++20 on x86-64 with AVX2, POPCNT and BMI2. For SAT install the same python-sat as in the [previous environment](../phase80/README.md). The short controls replay the original 3,521-type ledger and the 682-edge and negative controls, recompute model hashes, check receipts, repeat opposite matching and run the construction walk. Run the commands in each branch report for full numerical regeneration.

~~~sh
python3 -B check84.py
mkdir -p /tmp/cnf84
python3 -B decision84.py --emit /tmp/cnf84
python3 -B build_paper.py
~~~

The 84-edge-direction conjecture, full profiles A, B, C and cases with at least 57 even squares remain unresolved. No award, submission or independent priority claim is made.
