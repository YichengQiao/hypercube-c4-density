# Sharp seven-cube sections and the twelve-hole bound in profile A

**yicheng qiao · 3 December 2026.** In a square-free seven-cube, specifying 53 edges in one direction gives a maximum of **297** total edges. Specifying 52 gives a maximum of **300**. In a square-free eight-cube with direction counts `88,85,85,85,85,85,85,85`, either side of any 85-edge direction contains **12 to 28** missing edges of the 88-edge direction. At twelve, the ordered facet sizes are (298,300), (299,299) or (300,298). The unrestricted eight-dimensional maximum is still 682 or 683. [Paper](paper.pdf) · [TeX source](paper.tex) · [Author sources and review dates](sources.json) · [Public upper bound](https://arxiv.org/abs/2611.27284v2)

| Result | Physical or finite evidence | Lean status |
|---|---|---|
| 53 fixed edges, 244 other edges attainable | [297 raw edges](construction/h11-297.edges), 672 squares, histogram 0/117/0/555/0 | `Witness297.actual` reads the file |
| 245 other edges impossible at 53 fixed | [1,166,380,800 labelled half-pair and spectrum checks](joint/at245.json), [3,182 records to 355 marked orbits](joint/orbits.json), [355 DRATs and C audit](eleven/replay.json) | `Holes68.H245.noPhysicalBoard` rules out every submitted physical representative. `Paper68.exact53` takes the universal seven-cube ceiling as input |
| 52 fixed edges, 248 other edges attainable | [300 raw edges](next12/h12-300.edges), 672 squares, histogram 0/108/0/564/0 | `Witness300.actual` reads the file |
| 249 other edges impossible at 52 fixed | [122,100 placements, two geometry implementations](next12/cut-audit.json), three marked orbits, [38 alternative C-checked refutations](next12/labelled.json) | `Holes68.H249.noPhysicalBoard` rules out the three representatives on real edges. `Paper68.exact52` takes the universal seven-cube ceiling as input |
| 12--28 holes throughout A; six-direction totals at twelve | Six ordinary directions contribute 510. At most 264 lie in the other facet. Delete vertical edges to reduce a proposed small-hole side to exactly 53. At twelve the 52-edge ceiling limits the chosen side to 248 horizontal edges | `Paper68.threshold`, `Paper68.twelve`, `Paper68.boundary` quantify the original eight-cube and retain the seven- and six-dimensional inputs |
| Any two light axes give at least nine holes on either parity side | Five common directions contribute 425. The far four five-cubes contribute at most 224; the near side has at most 160 plus five times its holes | `Parity68.cut`, `Parity68.equality` with the stated local capacities |

The local Q1--Q4 tables come from two previously replayed capacity algorithms. The Q5 and Q6 census supplies the extremal coordinate spectra. Records, input hashes and the independent count of every square in those high layers appear in the joint proof directory. The upper-bound coverage from every physical hole set to the 355 or three terminal records uses executable enumeration and is documented as an external input to the assembled Lean extrema. The geometric projections, integer reductions, terminal physical semantics, signed LRAT checks and explicit witnesses have individually named Lean theorems. All results above allow even and odd square occupancies. [Coverage proof](joint/README.md) · [Q5/Q6 inventory](joint/catalogues.json) · [Q1--Q4 table audit](../phase63/localproof/README.md) · [Terminal proof semantics, axioms and timings](h11sat/README.md) · [Twelve-hole computation](next12/README.md)

## Remaining eight-dimensional work

At twelve holes the three ordered horizontal totals on the two sides are **246/264**, **247/263**, **248/262**. The respective seven-facet totals include 52 and 36 heavy edges. An A extension must additionally realize the six exact directional sums of 85 and 85 independent joining addresses in the actual intersection graph. A complete sweep of a single twelve-hole isometry type with all near-side squares odd excludes its 512 feasible near facets (128 equivalence classes); the far side and join are unrestricted. The 671-edge positive control and the A-shaped 683-edge negative control with 28 squares have original endpoint lists. [Matching proof and controls](construction/README.md)

In the separate fixed, oriented 302-edge seven-facet chart, all 291 slack-one orbits (578 labels) close. The latest frontier has **1,574** orbits, with **3,130** chart labels, at slacks two through four. The complete word tables were independently regenerated and three boards have additional direct DRAT checks. This frontier covers a single rooted chart. The two independent filters on the 83 marked eleven-hole records and all weight-two parity margins of the 3,034 two-period masks are retained for comparison. [Frontier and method](root1/README.md) · [Exact remaining rows](root1/remaining.txt.gz) · [Two-coordinate margins](cuts/periods.json)

The full A formula now also has seven one-coordinate and 21 two-coordinate count intervals. It has 24,560 variables and 152,120 clauses. CaDiCaL and Glucose each received a budget of 90,000 conflicts and returned UNKNOWN, in 5.23 and 2.33 CPU seconds. Their peak process memory was 104,340 KiB; neither run closed the full A decision. The original graph-to-formula map fixes only the 88-edge axis by relabelling, counts real edges on eight axes and tests all 1,792 squares. Each implied interval is on actual heavy-slot addresses. Run `python3 -B adecision.py` to check the model digest. [Full-A budget and formula hash](adecision.json) · [Physical A and phase-43 count encoding](../phase56/decision-a/README.md)

The Lean profile classification gives A, B and C for a counterexample to the light-direction claim. This release leaves A open after the twelve-hole restriction. B and C await A. A proof that every 683-edge graph has a direction of at most 84 would still leave those low-direction graphs relevant to the unrestricted extremal question. The 682-edge raw certificate, the fixed A formula with all 1,792 square constraints, low-dimensional calibrations, and the phase-53 ledger were replayed. In phase 53 the historical residual was 3,521 types. Its subsequent phase-58 exclusion applies to A in that specified parameter family. The previously published upper bound 683 is a citation with a partial independent artifact replay. The final eight-dimensional upper-bound argument has no end-to-end Lean import here. [Control run](control-clean.json) · [Earlier restricted type coverage](../phase58/README.md) · [Published upper-bound replay boundary](../phase61/upper/prior/README.md)

## Reproduction

Use the public tag, Python 3.11 or newer, GCC/G++ with C++20 on Linux or WSL, pdfLaTeX, and Lean 4.19.0 at commit 6caaee842e94. The fast geometry generator uses BMI2; the independently implemented labelled geometry audit runs without BMI2. The software certificates assume the ordinary Lean native reflection trust boundary. The principal physical statements use only the bundled Lean standard library.

~~~sh
git clone --depth 1 --branch q8-facet53-v1 https://github.com/YichengQiao/hypercube-c4-density.git
cd hypercube-c4-density/jsp-000102/phase68
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
elan toolchain install leanprover/lean4:v4.19.0
export LEAN="$(elan which lean)"
python3 -B clean.py --lean "$LEAN" --receipt /tmp/sections-lean.json
python3 -B checks.py --extended --receipt /tmp/sections-native.json
python3 -B h11sat/lean.py --horizontal 245 --bridge --lean "$LEAN"
python3 -B next12/prove249.py --lean "$LEAN"
python3 -B build_paper.py --output /tmp/sections.pdf
~~~

The fresh 31-module Lean build used 158.202 CPU seconds. The extended 19-job native replay from the staged public tree used 82.084 CPU seconds, 123.344 wall seconds and 298,628 KiB peak child RSS. The clean geometry build freezes every Lean module and both endpoint inputs. Terminal replay regenerates the full physical CNF and obtains LRAT from the stored DRAT, checks that the reduced core is drawn from that exact CNF and validates the physical variable interpretations. The commands need no new SAT discovery. The source, proof and timing manifests cover distinct jobs, so adding discovery, standalone LRAT and physical replays would count some verification twice. The 355 compressed DRATs occupy 307,768 bytes. Their independent C replay took 15.077 CPU seconds. Their cold physical Lean replay used 141.836 CPU seconds and 811,916 KiB peak. The three twelve-hole physical proofs used a further 7.562 CPU seconds. Hardware-independent hashes, the actual per-module axiom output and individual native timings are included. [Lean source lock](lean-sources.json) · [Clean Lean log](lean-clean.json) · [Clean native log](public-replay.json) · [355 physical proofs](h11sat/bridge245.json) · [Three physical proofs](next12/bridge249.json) · [Release manifest](release-files.json)
