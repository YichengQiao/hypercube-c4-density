# Even squares in a hypothetical 683-edge graph

**yicheng qiao** · 4 December 2026 · [Paper PDF](paper.pdf) · [LaTeX](paper.tex) · [Versions of external sources](sources.json)

**Any free graph of size 683 must have at least 55 squares containing zero or two selected edges.** This computer-assisted result raises the prior threshold of 53. It applies to every direction profile. The corresponding Lean implication **takes explicit external premises** for geometric coverage, density tests and earlier results. It does not settle existence. The public upper bound of 683 is external to Lean.

## Main statements and proof boundaries

| Scope | Lean declaration | Boundary |
|---|---|---|
| Defect count and directional parities on physical edges | Parity81.physical | Standard axioms |
| For any specified direction i with v crossing defects, some nearest odd repair uses at most max(0,v−2) edits there | Column81.optimal, Shore81.strict | Standard axioms. A nearest repair is supplied as input. The optimal repair may change with i |
| Equality at v=3 in a free 449-edge example | Sharp81.pack, Sharp81.sharp | The [graph checks](sharp/) add Lean.ofReduceBool. The weighted packing argument uses standard axioms |
| Physical boundary identity, short columns and overlap for small vertical sets | Budget81.balance, Budget81.price, Budget81.short, Anchor81.anchors | Standard axioms |
| Physical reduction of every 53-defect input with a nearest odd graph at distance 15 | Threshold81.list, Threshold81.reduce | Standard axioms |
| Defect threshold 55 | Threshold81.close, Threshold81.fiftyFive | Conditional on the geometric covers and refutations in [Threshold81.lean](Threshold81.lean) and the previous inputs below |
| A facet with 51 heavy and 246 ordinary edges in profile A | Q481.separate | Conditional on earlier hypotheses and matching refutations. Also inherits Lean.ofReduceBool |

A minimizing count of directional **defects** is distinct from the smallest direction count of **edges** in the original question. A local A-facet exclusion leaves [ten spectra](q4/ledger.json) with one column of size 38. All five others must have size at least 40. The whole A profile, B, C and the minimum-at-most-84 assertion are undecided.

## Where every minimum went

At 53 defects and 683 edges, the least directional defect count is odd and at most 13. For a minimizing direction choose a nearest fully odd repair with the fewest edits along that direction. Write z for this edit count.

* **1 and 3** were excluded earlier. [Fresh density checks](history/field.json) reject all 50,911 historical words without earlier role pruning. The driver verifies 53 defects and the corresponding minimum directly. It checks 9,948,902 masks. Eleven need the deeper test. See [earlier geometric inputs](prior/).
* **5** and **7 with z ≥ 2** are excluded by [new geometric and density tests](five/README.md) with a full repeated run.
* **7 with z = 0** has [485,576 tested words](flat/README.md). The complete geometry was independently regenerated and the physical squares and terminal linkage checked. The 82,094,723-mask sweep ran once. **7 with z = 1** has [69,265 words](seven/README.md). For the 18 deepest roles across both cases independent SAT encodings and C-checked DRAT proofs are supplied. These proofs cover 18 roles only.
* **9** inherited the [18+26 restriction](../phase80/README.md). The [new sweep](axis/README.md) rejects all remaining cases. The [original 3,521](../phase80/ledger/) and [an unconditional Lean orbit proof](../phase80/kernel/) remain available.
* **11** had already been excluded. A [fresh density run](eleven/checked.json) directly rejects all 5,618 catalogue inputs. **13** is impossible at distance fifteen by the [earlier radius and patching argument](prior/48-thirteen.md). This last proof was not rerun here.

Earlier dependencies include the [defect floor](../phase77/prior/46.md), [radius classification at 53](../phase80/prior/48.md), [universal distance floor](../phase77/prior/39.md), [empty-square and transversal bounds](../phase79/general/README.md), [connectivity](../phase80/broad/README.md) and [positive loss](../phase80/connected/README.md). The universal distance bound is used even after making changes that alter the defect count. No global 683 upper bound is needed for the new threshold argument. The historical coverage is inherited. Prior snapshots preserve original relative references, some of which require the original working tree. This archive does not package or reprove all previous computations.

The [alternative loss test](peel/README.md) excludes a minimum of three across all tied closest words. Transfer81.smaller states the conditional implication. This result is superseded by the threshold here and is not used to prove it.

## Reproduce

Start in this directory of tag q8-defect55-v1. Use Lean 4.19.0 commit 6caaee842e94. No Mathlib is needed. For a kernel-only check copy just Standalone.lean to an empty folder and run `lean -j1 -DwarningAsError=true Standalone.lean`. The modular route includes the facet and sharp-example modules. The output folder must initially be absent.

~~~sh
python3 -B verify81.py
python3 -B main81.py --lean lean --receipt /tmp/one81.json
python3 -B ../phase76/build76.py /tmp/full81 --lean lean --receipt /tmp/log81.json
python3 -B ../phase76/last76.py /tmp/full81 --lean lean --receipt /tmp/log81.json
python3 -B ../phase77/last77.py /tmp/full81 --lean lean --receipt /tmp/log81.json
python3 -B ../phase78/last78.py /tmp/full81 --lean lean --receipt /tmp/log81.json
python3 -B ../phase79/last79.py /tmp/full81 --lean lean --receipt /tmp/log81.json
python3 -B ../phase80/last80.py /tmp/full81 --lean lean --receipt /tmp/log81.json
python3 -B last81.py /tmp/full81 --lean lean --receipt /tmp/log81.json
~~~

The [297-module build](lean-all.json) used 1,184.046 CPU seconds, 1,277.304 summed elapsed seconds and 4,767,688 KiB peak per process on Windows. The [single-file build](lean-main.json) used 175.906 CPU seconds. Threshold81.fiftyFive and Column81.optimal printed `[propext, Classical.choice, Quot.sound]`. These lists do not remove theorem premises. The modular build also checks Q8Directions.counterexample_profile, Q8Certificate.atLeast682 and Q8Certificate.plus08_hasCycle.

For native controls use Linux with Python 3.12, gcc, g++ supporting C++20, GNU time and x86-64 with AVX2 and BMI2. Use a virtual environment. The paper requires pdfLaTeX.

~~~sh
python3 -m pip install -r requirements.txt
python3 -B check81.py /tmp/check81.json
python3 -B sharp/control.py
python3 -B build_paper.py --output /tmp/paper81.pdf
~~~

The [12 controls](checks.json) used 162.852 CPU seconds in the release directory. They check the original 682 graph, negative examples, the original ledger, the models, minimum eleven, the whole new minimum-nine sweep, the five/seven geometry, stored loss and one-edit cases, the 18 DRAT refutations and the facet inventory. Separate full sweeps follow.

~~~sh
python3 -B history/replay.py --two
python3 -B five/replay.py
python3 -B seven/verify.py
t=$(mktemp -d)
python3 -B flat/geo.py "$t"
python3 -B flat/audit.py "$t"
python3 -B flat/solve.py "$t" --two
python3 -B seven/spins.py --flat --scratch "$t"
python3 -B peel/check.py --full
python3 -B q4/replay.py --full
~~~

Measured CPU seconds by component include 180.434 for the 1/3 density replay, 9.555 for 11, 440.695 for the five/seven sweep, 245.254 for one vertical edit at seven, 1,175.674 for zero at seven, 108.159 for nine and 457.677 for the auxiliary loss search. The [local A matching sweep](q4/README.md) took 1,399.267 CPU seconds, including host work during 133.275 elapsed seconds associated with GPU runs. Only shard zero of sixteen also received a full CPU matching scan. The commands above select CPU by default. Timings omit some trial, preparation and repeated runs. All work used local resources.

## Whole-profile tests

[decision81.py](decision81.py) extends the [unconditional model](../phase80/WHOLE.md) by a parity bit per square and a sum counting even squares. For each four-input truth-table assignment the output is the parity. Negating the output gives the even indicator. Pinning or bounding the exact sum supplies the stated defect constraints. Defect count is invariant under every symmetry used by the earlier model. Tests compared all 875 ordered three-cube profile/defect pairs with brute force, finding 172 feasible. The combined A formula has 21,040 variables and 112,743 clauses.

[All four runs](decision.json) returned UNKNOWN at 120,000 requested conflicts each, using 23.204 CPU seconds and peak 91,596 KiB. The first tests D ≥ 55. The others partition it into D = 55, D = 57 and D ≥ 59 by oddness. Run `python3 -B decision81.py --emit DIR` to export the CNFs into an existing folder. Repeat trials with `--record` in a disposable checkout. No complete A refutation or reliable estimate of its cost or proof size exists. See also the [previous unrestricted layer walk](../phase80/walk.json).
