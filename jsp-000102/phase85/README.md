# Four excluded facets in profile A and restrictions at 57 even squares

**yicheng qiao · 4 December 2026** · [Research note](paper.pdf) · [TeX](paper.tex) · [Lean core](Standalone.lean)

**Open.** No 683-edge witness and no complete exclusion of profile A, B or C. In particular we have not established the conjectured direction of size at most 84. The [published interval](https://arxiv.org/abs/2611.27284v2) is still 682 to 683. The upper bound is external to our Lean work. See [version checks](sources.json). The 682-edge example is due to [minamominamoto](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json).

## Results

* Assume profile $(88,85^7)$. On cutting along an 85-edge axis, suppose the 297-edge facet has counts $(38,40,41,41,43,43,51)$, with the last axis distinguished. The 301-edge opposite facet cannot be entry 51, 52, 69 or 70 in the zero-based [77-class census](../phase84/spectrum/REVERSE.md). The [native proof](q5/README.md) leaves 73 classes on 37 pairs of six-cubes. There are 747,664 combinations still admissible after necessary quota tests, before the full tests of the remaining classes. The 73 classes have 19 components under one-for-one exchanges [up to isometry](components.json.gz). The next smallest by minimum array count is 21,22,35,36. This excludes neither the entire 297-edge facet distribution nor the profile.
* Let $D$ count even-occupancy squares, $v$ be the smallest number of those squares using an axis, and $T$ the minimum number of toggles to make all squares odd. The [earlier floor](../phase84/) is $D\ge57$ for any hypothetical square-free 683-edge graph. At $D=57$, the new results leave **$T=15$ with $v=5,7,9,11,13$** or **$T=17$ with $v=5,7$**. These are necessary conditions. The last [two covers](open17/) are unresolved. When $v=13$ some minimizing axis has no facet repairable by one edit.
* At $T=15$, for **all D and all profiles**, every shortest repair has at least five edits each meeting at least four even squares. At $D=57$ every such edit set also has positive loss at every edge. For the general conclusion we need the latter constraint only when the nested-set inequality and the unique core force $D=57$.

## What the proofs cover

| Statement or external computation | Kernel statements and additional premises |
|---|---|
| Split a real cube graph, change one layer, use a 43-edge matching | Layers85.split, Layers85.transfer, Layers85.fortyThree and Rect85.exposed, Rect85.saturated, Rect85.branch. The matching and site partition are supplied. |
| [Fixed markings](q5/) | Rect85.compulsory and Rect85.compulsoryJ, given conflict for a forbidden marking and validity of its replacement. |
| Change part of a shortest word | Exchange85.replace. Exchange85.intersection also needs the no-isolation premise. |
| [Positive loss](zero/) and [five edits](loss/) | Peel85.adjacent13, Peel85.exception14, Peel85.schedule under incidence premises. Subset85.unionBound and Subset85.core are physical inequalities. Subset85.noEleven needs an explicit finite rejection premise. |
| [Radius](radius/), $v=1$ at [15](unit/) and [17](one/), $v=3$ with [one crossed edge](arms/) or [none at 15](three/) and [none at 17](triple17/), [$v\ge11$ at 17](high17/) | Cases85.reduce uses a closest repair. Cases85.remaining assumes Cases85.Inputs. |
| $v=9$ at 17, [first pass](vnine/) and [completion](fast17/) | Cases85.fiveSeven additionally assumes Cases85.closed at 17 and 9. Clip85.upper covers an abstract scoring expression only. |
| [Three one-edge facets](top/) | Minima85.three, Minima85.pivot given the simultaneous-facet exclusion. |

All complete numerical exclusions in this release use native coverage and pricing or matching. None is claimed to be a closed Lean theorem without those computations. A hash check verifies identity only. The 222 DRAT proofs certify terminal spin formulas for small crossing counts. They are checked by a separate C executable. The 3,521 entries from the historical $D=53$ ledger are replayed as control inputs by phase66/native.py. See [phase 81](../phase81/) for the broader computer-assisted closure and [phase 66](../phase66/) for the physical formal pilot. They are not 3,521 new Lean proofs.

## A decision and controls

The original [whole-profile encoding](../phase80/whole.py) and [facet strengthening](../phase84/decision84.py) remain available. The 1,024 physical literals, 1,792 square clauses, and exact direction counts are retained. Coordinate permutations first place the heavy direction at index zero. Take a lexicographically greatest graph in its orbit under translations and ordinary-axis permutations. Its first 48 ordered edges dominate the prefixes of every tested motion. This justifies the simultaneous comparisons, without assuming that these comparisons give a unique representative. Every facet inequality applies in the resulting frame. The repair is transported with the graph.

[decision85.py](decision85.py) adds one literal per edit. Square parity of the edits is opposite to that of the target, and the edit count is 15 or 17. Both tests require $D=57$, directional defect counts at least five and edit degree at most four by shortestness. At 15 require positive losses and at least five edits incident to four or more defects. In a seven-bit incidence sum, bit two detects counts 4 to 7. Existential selector flags only need to imply eligibility. A length-17 satisfying assignment need not have minimum distance 17. Its physical graph would still be a valid witness.

The two formulas cover A at $D=57$ given the external exclusions. Neither has a fixed individual pattern. The previous A model covers the remaining $D\ge59$ case. On the three-cube the repair counters and parity translation agree with exhaustive enumeration on all 11,375 ordered profile, defect and word-length queries. The extra eight-dimensional inequalities are absent in this control. Both new models returned UNKNOWN at a 120,000 conflict budget each. [Records and CNF hashes](decision.json). The 682-edge [positive control](witness.json) has no four-cycle. Adding edge 0–8 produces five. The 24,000-step matching walk in [short checks](checks.json) reached 682.

## Reproduce

Start in this folder of tag q8-facets-and-repairs-v1. The toolchain is Lean 4.19.0 commit 6caaee852e94 with the standard library only. For the single-file route, copy Standalone.lean alone into an empty folder and run `lean -j1 -DwarningAsError=true Standalone.lean`. For the full route, the build directory must initially be absent.

~~~sh
python3 -B verify85.py
python3 -B main85.py --lean lean --receipt /tmp/one85.json
python3 -B ../phase76/build76.py /tmp/full85 --lean lean --receipt /tmp/log85.json
for n in 76 77 78 79 80 81 82 83 84 85
do
  python3 -B ../phase$n/last$n.py /tmp/full85 --lean lean --receipt /tmp/log85.json || exit 1
done
~~~

[Axioms and core build](lean-main.json) · [Full modular build](lean-all.json) · [Inventory](release-files.json) · [Physical A replay](cold-A.json) · [Related cases](cold-related.json)

The core prints 21 names with standard axioms only. The full dependency tree also includes earlier native Lean evaluations. The modular log records axioms separately. Run the following in Linux or WSL with Python 3.11+, GCC C++20, AVX2/BMI2/POPCNT, and the [pinned SAT environment](../phase80/README.md). The proofs in the branch directories have their own regeneration commands. pdfLaTeX is used for the paper only.

~~~sh
python3 -B witness.py
python3 -B check85.py
python3 -B replayA85.py
python3 -B replayRelated85.py
python3 -B distance.py
mkdir -p /tmp/cnf85
python3 -B decision85.py --emit /tmp/cnf85
python3 -B build_paper.py
~~~

## Measured costs

Building all 328 modules from fresh sources cost 1,272.45 CPU seconds with 4,767,772 KiB peak for the largest individual compilation. The separate 21-theorem kernel build cost 182.64 CPU seconds. The repeated physical A runs and controls took 754.11 CPU seconds. The two SAT pilots together with the three-cube checks took 21.98 CPU seconds and 283,676 KiB peak RSS. Their uncompressed formulas are 12.52 and 10.14 MB. Neither produced a complete proof. A successful whole-profile DRAT size and runtime cannot be estimated reliably from these capped attempts. The distance-15 three-crossing field search used 1,882.39 CPU seconds and its separate audit 159.12. The singleton-facet geometry and field stages used 457.71 CPU seconds. The other counts and costs are in the branch reports. Separate pilots, compilation and reruns are additional. No paid compute or submission was used.
