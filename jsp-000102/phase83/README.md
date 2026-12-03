# A forbidden facet in profile A and the case of 55 even squares

**yicheng qiao** · 4 December 2026 · [paper](paper.pdf) · [LaTeX](paper.tex) · [previous findings](../phase82/README.md)

Profile A has directional edge counts (88,85,85,85,85,85,85,85). This release excludes ordinary counts (38,40,40,40,44,44) in an ordinary seven-face with 51 heavy and 246 ordinary edges. Separately, at exactly 55 even squares, the minimum directional incidence is now restricted to 7 or 9 for any hypothetical square-free 683-edge graph. The finite exclusions are external inputs in Lean.

**The existence question is open here.** An edge count in a direction is different from its incidence, the number of even squares using that direction. The conjecture that at least one direction has at most 84 edges remains unproved. The known 682-edge construction passes the controls. The [public 683 upper bound](https://arxiv.org/abs/2611.27284v2) is an external result. Four author or project heads were checked against [earlier sources](../phase81/sources.json) at the UTC time in [sources.json](sources.json).

## What Lean proves

| Paper | Lean names | Trust boundary |
|---|---|---|
| 1 | Type83.distinguished, Type83.uniquePair | Unconditional for any physical graph with exactly one even column. Type83.profileA and Type83.profileB give the respective instantiations. Type83.smallFlat restricts repair parity at small crossing counts. |
| 2 | Five83.noExtreme, Five83.sixSeven | Implications from matching exclusions, capacities and earlier chamber bounds, including a spectrum restriction in the second implication. Imports Lean.ofReduceBool. |
| 3 | Residual83.remaining, Residual83.splitFive | Conditional on explicit radius and finite exclusion statements, including earlier phase 82 results |
| 4 | Loss83.four, Loss83.tied | Conditional on positive loss for every nearest repair. Loss83.load proves the general inequality. |

Arms83.pack proves a cardinality lemma for vertical sites. Alone83.isolated gives physical endpoint charge bounds. Minima83.five proves the five-axis count at thirteen. The large geometry, role and matching searches, including completeness of historical catalogues, remain outside Lean. No DRAT or Lean certificate for the whole A model or either residual incidence is supplied.

## Searches

The following timed stages overlap some repetitions. They do not give an all-inclusive cost. All ran on local hardware.

| Domain | Inputs to final test | CPU seconds and scope |
|---|---|---|
| [A, one 38 and three 40s](loose/README.md) | 189,057 mandatory boards including two additional spectra at the 5+8 split | 1,024.09 CPU s for original timed stages, including host time during 25.95 s of GPU-assisted work |
| [Positive loss](pair/README.md) | 1,723 isolated placements and 240,803 nonisolated words | 265.03 CPU s including the prefix bank |
| [Five, vertical edits](arms/README.md) | 109,428 words | 249.96 CPU s including independent geometry check |
| [Five, 5+10](nested/README.md) | 1,009,079 words | 1,550.17 CPU s including audit |
| [Five, 6+9](six/README.md) | 589,550 words | 910.19 CPU s including audit |
| [Five, 7+8](pair/README.md) | 319,475 words | See separate example, generation and propagation logs in pair |
| [Eleven](top/ELEVEN.md) | 479,753 patterns | 540.81 CPU s, cold replay |
| [Thirteen](top/README.md) | 52 patterns and a five-facet cut argument | 62.88 CPU s, cold replay |

The team subsequently reran the **complete opposite tests** with the CPU worker. [Last two](cpu-far.json) and [earlier cases](cpu-early.json) used 151.30 and 896.08 CPU seconds, including preparation. Use `python3 -B replicate83.py` and `python3 -B replicate83.py --early`. Eight nonempty domains matched the saved physical counts, all row digests and rejection counters. A ninth has no boards. The outer shell timeout of the earlier-cases run reported a nonzero exit after the original time allowance was extended and the Python driver had saved its complete receipt. Every comparison subprocess had succeeded before that write. The release verifier checks each nonempty domain against the archived counters. This replay supersedes the initial timeouts documented in loose. Neither replay regenerates the prism census.

For the flat five-crossing exclusion, the independent audit checks the physically emitted rows and the quotient, not the upstream enumeration. At 7+8 the transfer uses both prior splits. The zero-loss proof in the same directory does not use their exclusions, so the dependency is acyclic. Nine local A spectra with a 38 remain open. The all-even ones must split 6+7 in missing heavy edges along 38.

## Residual SAT model

[decision83.py](decision83.py) retains the [physical graph, exact columns and symmetry conditions](../phase80/WHOLE.md) and the [odd-source extension](../phase82/README.md). Require 55 even squares, 15 edited edges and one incident odd square of the **target** per edit. The latter is exactly positive loss. Bound all crossing counts from below by v. At least one of eight selector bits is true. Each true bit requires equality on that axis and at most 3 vertical edits when v=7, at most 4 when v=9.

Every remaining A graph at D=55 can use a preferred minimum repair for a minimizing direction. Transport this graph, repair and selector simultaneously when imposing the lexicographic comparisons. An axis is never fixed in advance as the minimum. Conversely a satisfying assignment immediately gives the graph in the physical variables. The two cases are disjoint in v. Cases with other defect counts require the separate [whole A model](../phase80/WHOLE.md).

The three-cube test checks all 875 ordered profile/defect pairs against actual graphs and all three-edge edit sets, using minimum incidence one, a pivot cap of one and positive loss. It finds 51 feasible pairs. The [two A runs](decision.json) each used 35,062 variables and 234,857 clauses. Both returned UNKNOWN after roughly 120,000 conflicts each. Total 16.89 CPU seconds and 181,264 KiB peak RSS. There is no defensible estimate of complete proof size from this run.

## Reproduction

Start here in tag q8-min-seven-nine-v1. For the core proof copy Standalone.lean to an empty directory and use Lean 4.19.0, commit 6caaee842e94, with `lean -j1 -DwarningAsError=true Standalone.lean`. This uses only the standard library. The full module output directory must be absent initially.

~~~sh
python3 -B verify83.py
python3 -B main83.py --lean lean --receipt /tmp/one83.json
python3 -B ../phase76/build76.py /tmp/full83 --lean lean --receipt /tmp/log83.json
for n in 76 77 78 79 80 81 82 83
do
  python3 -B ../phase$n/last$n.py /tmp/full83 --lean lean --receipt /tmp/log83.json || exit 1
done
~~~

[Core log and axiom printouts](lean-main.json) · [module logs](lean-all.json) · [hash manifest](release-files.json) · [independent controls](checks.json)

See [phase 82](../phase82/README.md) for the native environment. Use Python 3.11+, C++20 on Linux x86-64 with POPCNT, AVX2 and BMI2, and python-sat with CaDiCaL 1.9.5 for the SAT pilots. The short tests include the 3,521-case original ledger, positive and negative controls, model hashes, tests at minimum incidence thirteen and partial matching replays. Full search commands are in the individual reports above.

~~~sh
python3 -B check83.py
mkdir -p /tmp/a83
python3 -B decision83.py --emit /tmp/a83
python3 -B build_paper.py
~~~

Use --record on decision83.py in a disposable checkout for fresh conflict-limited solves. Raw search status, program receipts and printed axiom lists have separate meanings. Explicit hypotheses remain necessary even when absent from the axiom list.
