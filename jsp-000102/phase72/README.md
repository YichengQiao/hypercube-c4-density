# Excluding twelve-hole sides in eight-cube profile (88,85⁷)

**yicheng qiao** · 3 December 2026 · [Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean graph theorem](NoTwelve72.lean) · [Printed axioms](lean-clean.json)

In a square-free eight-cube of profile A, **each side of each of the seven ordinary cuts has between 37 and 51 selected heavy edges**. Equivalently it contains between 13 and 27 of the 40 missing heavy edges. A side with 51 selected heavy edges is already maximal in that direction. The argument rules out the entire branch with a twelve-hole side. No assumption about a second cut or about square parity is needed.

The exact eight-cube maximum remains **682 or 683**. The [known 682-edge witness, negative control and three-profile classification](../phase71/legacy.json) were checked in Lean. The first job in [the release-tree check](public.json) also rechecks the 682 distinct edges and all 1,792 squares, the negative controls and the [3,521-type historical ledger](../phase58/README.md). The upper bound 683 of [Zhou et al.](https://arxiv.org/abs/2611.27284v2) remains external to Lean. [Reference versions](sources.json)

## What the proofs cover

| Claim | Lean statement | External inputs |
|---|---|---|
| No twelve-hole side and both resulting bounds on all cuts | `NoTwelve72.noTwelve`, `NoTwelve72.limits` | Section bounds and two horizontal-data coverage hypotheses |
| A side with 51 heavy edges cannot gain one locally | [`Promote72.maximal51`](Promote72.lean) | Same matching coverage and two section bounds |
| Matching obstructions and the cost of restoring one ordinary edge | [`Paper72.pack`, `Paper72.noExpansion`](Paper72.lean), [`Joint72.impossible`](Joint72.lean) | Explicit matching partitions and relations |
| Three exceptional pairings of the primary scan, in actual eight-cube coordinates | [`Exceptional72.allPacked`, `Exceptional72.excludes`](exceptions/README.md) | Only the given physical seeds, with no catalogue assumption |
| Sharp 244 bound when six ordinary counts are odd and a designated count is at least 52 | [`Odd72.exact244`](far/README.md) | Capacity and chart cover |
| Inclusion in the 20 maximal lists, and sheet sizes 123+124 | [`P247.covered`, `P247.split`](p247/lean/README.md) | Membership of the physical chart |
| Occupancies dominated by listed words in 3,594 terminal formulas | [`Trit72.covers` and five concrete range theorems](p246/lean/README.md) | Membership of the mask and quota |

The printed axioms of the main theorem are `propext, Classical.choice, Lean.ofReduceBool, Quot.sound`. The three individual exceptions use the three standard logical axioms alone. The general matching and restoration rules use only `propext, Quot.sound`. The axiom lists do not discharge theorem hypotheses. In particular, `Paper72.Coverage` and `NoTwelve72.Residual` require existence of disjoint matching obstructions in all the relevant horizontal configurations. Native enumeration provides the evidence for these statements. The project does not supply a Lean proof of those universal enumerations or of all the earlier low-dimensional catalogues.

## Geometry and evidence

With 52 heavy edges on one side the six ordinary counts there sum to 246, 247 or 248. The far side has 36 heavy edges. At each address three sets of edges are undetermined. A matching in the common graph of the two sheets joined by each set charges one omission per pair. An address of a selected near heavy edge left unmatched by all three matchings charges an additional omission. The total budget is 71, increased by at most one for each restored ordinary edge.

1. [Nine families](repeat/README.md) cover 248, 247 and every 246-side admitting another ordinary edge. They include [equal high sheets](highnew/FORCED.md), the 130+132 split [at minima 18, 19, 20](mixed/audit.md) and [21](min21/README.md), and [247-side inclusion lists](p247/README.md). Two programs checked 5,868 rows, including 45,849,626 pairings passing the separate matching bounds.
2. [Slot-count classification](p246/README.md) leaves 990,297 vectors in the chosen coordinate frames. [Independent color enumeration](colorcheck/README.md) gives 794,272 trials up to sheet exchange for the 203,027 representative vectors. After further identification the graph count is 774,146. We use the larger list. Even for counts dominated by a larger vector we retain every coloring that is not extendible.
3. [Final scans and replay commands](bulk/README.md) cover all 794,272 trials. Both agree on all 46,425,158 pairings passing the separate bounds. Matchings can differ. The primary scan has three exceptions, each resolved by a [kernel-checked packing](exceptions/Exceptional72.lean). The alternative scan resolves its own 225 exceptions using coordinate translations. Both sets of exceptional rows were rechecked individually on CPU. Zero pairings remain.

The geometric scans normalize only by simultaneous cube isometries and transport the directional quotas. Independent placements of the other sheets are fully varied. No invariant graph under a nonidentity group action is required.

## Rebuild

Clone tag `q8-no-twelve-v1` and enter `jsp-000102/phase72`. Use Python 3.12, GCC/G++ with C++20 on 64-bit x86 with BMI2 and the Lean 4.19.0 executable (commit `6caaee842e94`). Lean uses its bundled libraries. The recorded native computations used Linux under WSL and the Lean runs used Windows Lean. Keep Python assertions enabled. Use several GB of scratch space. The [base archive](../phase70/README.md) has no precompiled modules.

~~~sh
set -eu
python3 -m pip install -r requirements.txt
LEAN="$(elan which lean)"
w="$(mktemp -d)"
python3 -B verify72.py
python3 -B check72.py "$w/check.json"
python3 -B clean72.py "$w/lean" --lean "$LEAN" --receipt "$w/build.json"
python3 -B verify72.py --built "$w/build.json"
python3 -B far/all.py --lean "$LEAN"
python3 -B p247/lean/build.py --lean "$LEAN"
python3 -B p246/replay.py --receipt "$w/246.json"
python3 -B p246/lean/all.py --lean "$LEAN" --jobs 3
python3 -B decision.py --emit "$w/cnf"
python3 -B build_paper.py --output "$w/paper.pdf"
~~~

For full placement regeneration follow **both** [repeat](repeat/README.md) and [bulk](bulk/README.md). Those commands can accelerate matching on a local NVIDIA GPU. CPU-only scans are supported and can take substantially longer. A hash comparison or a short control run alone does not rerun the placement searches. The physical certificate builders emit all additional Lean modules and LRAT data from the sealed source and regeneration inputs. [Prior phases](../phase71/README.md) supply the earlier bounds and their trust assumptions.

## Costs and next decision

| Recorded component | CPU seconds |
|---|---:|
| [123 main modules](lean-clean.json) | 543.227 |
| [3,594 chart proofs, five fresh builds](p246/lean/all.json) | 1,284.009 |
| [Full C replay of the 3,594 refutations](p246/cold.json) | 301.516 |
| [20 chart proofs](p247/lean/P247.json) | 48.434 |
| [Nine-family independent repeat](repeat/summary.json) | 628.428 |
| [Primary final scan](bulk/primary.json) | 455.840 |
| [Independent final scan and repair](bulk/README.md) | about 532 |
| [Twenty checks on the release tree](public.json) | 157.150 |
| [Bounded decision trials](decision.json) | 10.998 |

This is a partial accounting. It omits the original nine-family runs, catalogue generation, the separate parity builds and exploratory work. Peak individual process memory in the main build was 1,570,116 KiB. The five chart builds generated 1,444,393,434 bytes of compact LRAT data. Only local hardware was used.

The remaining [complete profile-A model](decision.py) uses all 1,024 cube edges. At the 51-edge threshold, a missing heavy edge must belong to a square with all three mates chosen on the same side. The selected count sets the threshold wires, and a true selector for any such square satisfies its implications. This gives an extension of every genuine candidate. All 16 two-cube truth patterns and the previous 65 threshold controls pass. The formula has 63,438 variables and 357,542 clauses. Both solvers returned **UNKNOWN** at 80,000 requested conflicts each. The next cut size to investigate is 13 holes. Profiles B and C remain undecided.
