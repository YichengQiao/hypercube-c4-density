# Excluding simultaneous twelve- and thirteen-hole sides in profile (88,85⁷)

**yicheng qiao** · 3 December 2026 · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Graph theorem](Paper71.lean) · [Axioms and clean build log](lean-clean.json)

The eight-cube maximum is still 682 or 683. In profile A, call the 40 omitted edges of the 88-edge direction holes. If an ordinary coordinate splits them 12+28, each of the other six ordinary coordinates has **14 to 26 holes on each side**. This combines the exclusion of 12 and 13 on distinct coordinates with the [previous uniqueness result](../phase70/README.md).

Two sharp seven-cube results drive the research. Prescribing [51 edges](column/README.md) in one direction gives maximum total 299. Prescribing [50 edges](../phase72/c50/README.md) gives maximum total 302. [Sharp71.exact51 and Sharp71.exact50](Sharp71.lean) combine the attainers and exclusions under an explicit coverage premise. Both attaining graphs were checked on all 672 squares. For any square-free eight-cube with at least 683 edges, if two directions total at most 170, either direction has at most 50 edges in either side of the other. Indeed, 51 or more would leave at most 248 interior edges there, and at most 264 on the other side. The sum would be at most 682.

## What is formalized

* [Q8Directions.counterexample_profile](../phase56/formal/DirectionProfile.lean) gives profiles A, B and C. Subtract 85 from each of eight counts. The sorted nonnegative remainders partition 3. [Q8Certificate.atLeast682 and plus08_hasCycle](../phase56/formal/Certificate.lean) check the original witness and a negative control.
* [Bounds71.overlap](Bounds71.lean) leaves intersection sizes 3, 4, 5, 6. [Light71.smallPairFree](Light71.lean) proves the two-direction bound with explicit inputs. [Paper71.column51, noAdjacent and otherSides](Paper71.lean) make the numerical and geometric assumptions visible. The certificates establish the impossibility of the listed objects. They do not establish all the graph-to-list implications in `Paper71.Inputs`.
* [The three- and six-hole checks](../phase70/adj/README.md), [247](../phase70/next/README.md), [248](../phase70/last/README.md), [four](four/README.md), [42 joins](j42/README.md), [physical matchings](sites/README.md) and [five](five/README.md) document the reductions. There are 1,055 grouped boards at 51, 266 physical near boards, 2,786 four-hole formulas, 1,568 five-hole formulas and 1,404 projection formulas. The last three families have Lean refutations of the CNFs. The corresponding embeddings and case enumeration use native code. The final 448 physical matching exclusions and the grouped seven-cube exclusions also check physical semantics. The proof at 50 has its own [independent replay](../phase72/c50/independent.json).
* The main axioms are `propext, Classical.choice, Lean.ofReduceBool, Quot.sound`. Native evaluation is trusted. The explicit hypotheses additionally require the low-dimensional bounds, catalogue coverage and chart transport. The public upper bound of 683 is external to Lean. See the [source heads and UTC review time](sources.json), [Zhou et al.](https://arxiv.org/abs/2611.27284v2) and [upstream archive](https://github.com/lisresearchgroup/math-rsi/tree/v6/plugins/hypercube-extremal/archive/q8-683).

## Reproduce from a new directory

Clone tag `q8-twelve-thirteen-v1` of this repository. In `jsp-000102/phase71` use Python 3.12, GCC with C++20, and the actual Lean 4.19.0 binary at commit `6caaee842e94` with its bundled libraries. The native stages were run on Linux under WSL and the main Lean stages on Windows. The following shell commands use one clean work directory. Allow several GB of temporary space. The release stores compressed proofs or deterministic regeneration inputs. It does not require a private archive to check these local certificates.

~~~sh
set -eu
python3 -m pip install -r requirements.txt
export LEAN="$(elan which lean)"
w="$(mktemp -d)"
python3 -B verify.py
python3 -B legacy.py "$LEAN" "$w/legacy.json"
python3 -B replay.py --receipt "$w/native.json"
python3 -B decision.py --emit "$w/models"
python3 -B compile71.py base "$w/build" --lean "$LEAN"
for g in group adj four five j42; do
  python3 -B emit71.py "$g" "$w/$g.tar"
  python3 -B compile71.py "$g" "$w/build" --lean "$LEAN" --archive "$w/$g.tar"
done
python3 -B compile71.py final "$w/build" --lean "$LEAN" --receipt "$w/lean.json"
python3 -B verify.py --built "$w/lean.json"
(cd ../phase72/c50 && python3 -B scan.py 253 && python3 -B lean.py --lean "$LEAN")
python3 -B ../phase72/c50/lean.py --export "$w/extra"
python3 -B sharp.py "$w/build" "$w/extra" --lean "$LEAN" --receipt "$w/sharp.json"
python3 -B build_paper.py --output "$w/paper.pdf"
~~~

The base archive contains only source and data. [Previous release](../phase70/README.md) explains how to reconstruct it. `emit71.py` generates the new modules and certificates. Per-family hashes cover ordered pairs of filename and content hash. Use an empty build directory and run without Python optimization. The stored receipts report actual runs. Verification of a receipt alone does not execute Lean.

## Search and cost

[Decision model](decision.py) retains all real edges and coordinate squares. It uses the [prior orientation convention](../phase70/README.md) and adds bounds on both sides. No condition on square parity is imposed. The cases with zero or one twelve-hole cut both remain **UNKNOWN**. Two solvers per case requested 80,000 conflicts apiece. Neither whole case has an UNSAT certificate. B and C have not been decided. The [historical 3,521 types](../phase58/README.md) at D=53, minimum 9, split 16+28, (9,2), distance two, were already excluded for A by 2,961 parity rejects, one physical Lean chart and 559 native refutations. The ledger and the 682-edge control are included in the first native log entry.

| Local replay | CPU seconds |
|---|---:|
| [Original witness and classification](legacy.json) | 56.953 |
| [12 native jobs](native.json) | 592.482 |
| [Generate five proof families](emit.json) | 381.213 |
| [Repeat generation from release tree](public-regeneration.json) | 355.584 |
| [555-module Lean build](lean-clean.json) | 1,918.398 |
| [Three additional modules for sharpness](sharp.json) | 6.046 |
| [Four full-profile trials](decision.json) | 19.053 |
| [Independent 50-edge check](../phase72/c50/independent.json) | 22.810 |

The five generated families occupy 1,256,032,415 bytes before packaging. Peak individual process memory in the main Lean build was 1,567,888 KiB. These costs exclude development, earlier runs, parallel working-set overlap and network transfers. No paid compute was used.
