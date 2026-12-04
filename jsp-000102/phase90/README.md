# At least 59 even squares in any square-free 683-edge eight-cube graph

**yicheng qiao** · 4 December 2026 · [Paper](paper.pdf) · [TeX](paper.tex) · [Single-file Lean source](Standalone.lean)

A computer-assisted result rules out $D=57$ for every distribution of edges among the eight directions. Here $D$ counts coordinate squares with even occupancy. Combined with the earlier floor 57 and parity this leaves **odd $D\ge59$**. The extremal value remains 682 or 683. The assertion that every 683-edge example has a direction of size at most 84 is still open. We found no 683-edge example.

## Evidence and scope

| Claim or step | Lean declaration | What is checked |
|---|---|---|
| Sorted counterexample has one of three profiles | [Q8Directions.counterexample_profile](../phase56/formal/DirectionProfile.lean) | Arithmetic on sorted quotas, excess 3 |
| Theorem 1, exclusion and floor | Bound90.no57, Bound90.bound | Implication on actual graphs from explicit prior and current finite tests |
| Theorem 2, lexicographic choice and facet sizes | Pivot90.choose, Pivot90.shores | Kernel on actual edge labellings |
| [Flat case](flat/) | Flat90.transfer, Flat90.redFork | Copy arithmetic and incidence inequality |
| [One vertical edit](one/) | Single90.placements, Single90.paired | Slot counts and degree restrictions |
| [Two or three edits](multi/) | Pivot90.sites | Exterior count and sites of degree zero |
| [Two facet distributions in profile A](even/) | No new Lean theorem | Native enumeration, matching bounds and analytic cut inequality |

The previous [conditional incidence reduction](../phase89/Least89.lean) gives minimum incidence 13 and repair length 15. The new tests exclude the remaining 591,712 representative occurrences in three families. These counts are local to the reductions. The representatives describe edits, not full 683-edge graphs. The final group's [10,560 explicit words](multi/charts.gz) pass separate physical square reconstruction and an enlarged set of deletion masks. All families have zero unresolved cases. The checkers share some enumeration and propagation logic. Alternative placement controls are sampled.

Lean leaves Bound90.Before, Bound90.Tests and Stable89.floor as hypotheses. The program runs are evidence for the hypotheses. The logs and hashes are not kernel proofs of completeness. The main statement has the following axiom report.

~~~text
'Bound90.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The [original ledger and controls](controls.json) repeat the 682-edge verification, full-square negative tests and historical 3,521-class count. The later [phase 81](../phase81/) computational exclusion covers the entire 53-defect case. [Zhou et al. v2](https://arxiv.org/abs/2611.27284v2) report the public interval. The [source check](sources.json) records four repository versions and UTC time. We have no end-to-end Lean import of the [external upper bound](https://github.com/lisresearchgroup/math-rsi/tree/v6/plugins/hypercube-extremal/archive/q8-683). The [682-edge construction](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json) is by the cited author.

## Clean reproduction

Use the tagged repository with its inherited source directories. Run the following from **jsp-000102**. The single-file proof imports only Std from Lean 4.19.0, commit 6caaee842e94. The Python wrapper checks the compiler and builds in a fresh temporary directory.

~~~sh
python3 -B phase90/check90.py --recursive
python3 -B phase90/main90.py --lean lean
python3 -B phase90/build_paper.py
~~~

For the modular build from scratch use an absolute path to the pinned executable. The [modular log](lean-all.json) extends the previous clean 374-module build after checking its input hashes. The four new modules were compiled in that build tree. The [standalone log](lean-main.json) records a separate clean build and all nine axiom reports.

~~~sh
tool=$(which lean)
work=$(mktemp -d)
python3 -B phase76/build76.py "$work/modules" --lean "$tool" --receipt "$work/build.json"
for i in $(seq 76 90); do
  python3 -B "phase$i/last$i.py" "$work/modules" --lean "$tool" --receipt "$work/build.json" || exit 1
done
~~~

Native runs used Ubuntu through WSL, Python 3.12.3, GCC 13.3.0 and x86-64 with AVX2, BMI2 and POPCNT. Package versions for the SAT pilot and earlier controls are [pinned](../phase89/requirements.txt). The paper uses pdfLaTeX. For new native exclusions run

~~~sh
python3 -B phase90/flat/replay.py
python3 -B phase90/one/replay.py --full
python3 -B phase90/multi/replay.py
python3 -B phase90/multi/extra.py
python3 -B phase90/even/replay.py --full
python3 -B phase66/native.py
python3 -B phase90/fullA.py
~~~

The last command tests all 4,096 three-cube graphs and verifies the CNF hash. Use --record in a separate copy to repeat the budgeted SAT run. Run the additional flat controls from [flat/](flat/). Each subdirectory details inherited premises. Use the [previous release](../phase89/) and its cited predecessors to replay earlier exclusions. Accounting and pin checks alone do not rerun searches.

## Remaining cases and costs

The [full A pilot](fullA.json) has all 1,024 physical edge variables, 1,792 square constraints, eight exact quotas, the [inherited cuts](../phase89/) and $D\ge59$. Permuting coordinates puts the unique 88-edge direction first. The new cut is invariant under every permutation and the facet cuts cover both sides and all ordinary quota orders. No condition from the new opposite-facet audit is imposed. The [unstrengthened model](../phase56/decision-a/) does not rely on finite exclusions. The new run stopped at **UNKNOWN**, 250,000 conflicts, 41,454 variables, 297,651 clauses, 14,607,084 CNF bytes and 227,688 KiB peak RSS. No refutation size can be inferred.

Of 63,234 and 101,003 opposite classes for the two specified 297-edge facets, 26 and 31 respectively are ruled out. The remaining opposite facets have unique nearest odd labellings within six edits. The distance-six groups have only 52 and 65 distinct labelled nearest sources. Testing these sources together is a next step. General A graphs can avoid both facet patterns. B and C remain undecided.

| Selected stages | CPU seconds |
|---|---:|
| Clean flat and one-edit replays | 149.18 + 127.70 |
| Initial completed multi-edit stages and enlarged check | 409.99 + 16.92 |
| Separate clean multi-edit replay | 414.78 |
| Opposite screening and placement subprocesses | 143.1 + 88.5 |
| Lean standalone and four new modules | 189.78 + 4.35 |
| Full A including controls and original ledger suite | 13.91 + 10.51 |

These times omit some preparation, audits and repeated runs. Earlier trials stopped at 130 wall seconds on the last multi-edit row and 75 CPU seconds on near prisms. One capped opposite job subsequently closed. Only completed runs supply exclusions. Peak standalone Lean memory was 2,592,448 KiB. No paid resources were used.
