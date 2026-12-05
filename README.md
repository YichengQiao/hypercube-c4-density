# How many edges can a hypercube keep without a four-cycle?

**yicheng qiao** · [中文导读](README.zh-CN.md) · [Reproduce](#reproduce) · [Citation](CITATION.cff)

## Eight dimensions

**682 ≤ ex(Q₈, C₄) ≤ 683.** A graph with 682 edges is known. Whether a graph with 683 edges exists remains open.

The eight-cube has 1,024 edges and 1,792 coordinate squares. Every four-cycle is one of these squares, so the task is to keep at most three edges of each square.

- **Lower bound.** Lean checks [Minamoto’s 682-edge example](lean4/Main.lean).
- **Upper bound.** We cite [Zhou et al.](https://arxiv.org/abs/2611.27284v2) for 683. This bound has not been formalized here.

### What a 683-edge graph would require

Cut the cube along any coordinate. To make every square inside the two resulting seven-cubes contain an odd number of edges, **at least six edges must change in total**. Edges crossing the cut stay fixed.

Lean proves the deletion-only bound. When both additions and deletions are allowed, the proof also uses geometric reductions and 1,509 checked Boolean refutations.

[Eight-cube paper (PDF)](jsp-000102/phase92/paper.pdf) · [Lean sources, certificates and replay](jsp-000102/phase92/)

## Limiting edge density

Let **eₙ = ex(Qₙ, C₄)** be the largest number of edges that can be kept without a four-cycle. Let π be the limit of the fraction eₙ / (n · 2ⁿ⁻¹) as n tends to infinity.

**½ ≤ π ≤ 0.590882363799161605**

The displayed upper bound is rounded up from an exact rational. Its proof refines the flag inequalities of Zhou et al. and uses their seven-dimensional covering theorem. Whether π equals ½ remains open.

[Density paper (PDF)](paper/paper.pdf) · [Read online](paper/paper.md) · [Exact bound](jsp-000102/phase55/bound/terminal.json) · [Independent verification](jsp-000102/phase55/bound-audit/README.md)

## Results and evidence

<details>
<summary>Further results and checks from the density paper</summary>

### A restriction on six-dimensional faces

Call a six-face eligible if its subgraph occurs as a facet of one of ten specified seven-dimensional types. Thirteen eligible facets in a square-free seven-cube force the entire seven-cube to be one of those types. At most 68 of the 112 six-faces of an eight-cube can be eligible, or 64 when it contains no such seven-dimensional type. [Geometry and two enumeration methods](jsp-000102/phase55/flat/README.md)

### Two parallel squares at distance two

For any sequence of square-free graphs with limiting lower edge density at least 0.59088, at least 0.15658% of random pairs of parallel squares at transverse distance two, in the limit inferior, each retain three edges and have missing edges in different directions. The paper also gives a bound for finite dimension. [Theorem, exact constants and verification](jsp-000102/phase55/labels/README.md)

### The eight-dimensional search

The published interval is 682 ≤ e₈ ≤ 683. For 894 specified seeds of size 682, varying the edges in each designated 512-edge region and any one exterior edge never gives more than 682. The primary search covered all 166,612,992 such cases. A separate program checked all 325,416 base regions and 12,352 nontrivial exterior changes. [Coverage and controls](jsp-000102/phase55/build/README.md) · [Published eight-dimensional bound](https://arxiv.org/abs/2611.27284v2)

### Lean 4.19.0

The kernel checks the public 682-edge witness, the correspondence between four-cycles and coordinate squares, and the reduction from at least 683 edges to exactly 683. It also verifies a 96-edge six-cube with no four-cycle and 40 edges in each five-facet. The asymptotic results use mathematical arguments and exact computational checks. [Eight-dimensional formal statement](lean4/Main.lean) · [Six-dimensional certificate](jsp-000102/phase55/window/Physical96.lean)

</details>

<details>
<summary>Earlier eight-cube papers and proofs (phases 72–91)</summary>

These entries record the status at each release, newest first. Later results supersede some of the earlier bounds.

**At least five horizontal edits across every cut of a potential 683-edge eight-cube graph.** Lean handles four deletions and reduces mixed repairs to five numerical cases. A local argument and 64 checked Boolean refutations complete the mixed case. A, B and C remain open. [Paper](jsp-000102/phase91/paper.pdf) · [Reproduction](jsp-000102/phase91/)

**At least 59 even squares in any 683-edge square-free eight-cube graph.** The computational exclusion of 57 covers all directional profiles. A separate test excludes 57 opposite classes for two facet patterns in profile A. The Lean reductions take finite tests as premises. Profile A and the extremal value remain open. [Paper](jsp-000102/phase90/paper.pdf) · [Reproduction](jsp-000102/phase90/)

**Distance at least 17 from every optimal all-odd eight-cube graph.** A 683-edge square-free graph must differ in at least 17 edges from every 682-edge graph with odd occupancy on every square. Two additional facet distributions in profile A are excluded. At 57 even squares the minimum incidence equals 13. Lean independently checks a counting bound and one explicit obstruction. The larger exclusions rely on native computations. [Paper](jsp-000102/phase89/paper.pdf) · [Code and evidence](jsp-000102/phase89/)

**A sharp bound for four parallel additions and two exclusions in profile A.** A mathematical argument bounds a specified exchange from an all-odd 682-edge graph by 680 edges. Lean verifies the equality witness. Two further facet distributions are excluded. At 57 even squares the least directional incidence is now at least nine. The eight-cube decision remains open. [Paper](jsp-000102/phase88/paper.pdf) · [Proofs and replay](jsp-000102/phase88/)

**Two further facet distributions excluded in profile A.** Neither (38,40,40,41,43,44,51) nor (38,40,40,42,43,43,51) occurs on an ordinary cut, with 51 on the distinguished axis. In any 683-edge graph with 57 even squares, each axis participates in at least seven. These results use native computations and conditional Lean reductions. The full profile and the extremal value remain open. [Paper](jsp-000102/phase87/paper.pdf) · [Source and replay](jsp-000102/phase87/)

**An entire facet distribution excluded in profile A.** The 77 opposite classes for near counts (38,40,41,41,43,43,51) are exhausted. For any free pair with these complementary quotas at most 84 sites can be joined. Independently, a C₄-free graph with exactly 57 even squares and distance at least 17 from all-odd labellings has at most 681 edges. Both exclusions use native computations outside the Lean kernel. Profile A and the exact maximum remain open. [Paper](jsp-000102/phase86/paper.pdf) · [Reproduction and audit](jsp-000102/phase86/)

**Four opposite facets excluded in profile A.** With facet counts (38,40,41,41,43,43,51), 73 of 77 opposite classes remain open. For any profile with 57 even squares, the least repair distance is 15 or 17. At 17 the least directional square incidence is 5 or 7. The finite exclusions rely on native computations. The paper distinguishes the Lean graph lemmas from those external inputs. [Paper](jsp-000102/phase85/paper.pdf) · [Reproduction](jsp-000102/phase85/)

**At least 57 even squares.** Computer-assisted exclusions close every remaining 55-square case for a hypothetical 683-edge graph in the eight-cube. In profile (88,85⁷), a 38-edge column in the 51+246 facet splits 13 heavy omissions as 5+8 or 6+7. The Lean implications are conditional on external finite computations. The exact extremal value is still open. [Paper](jsp-000102/phase84/paper.pdf) · [Code and evidence](jsp-000102/phase84/)

**One profile-A facet spectrum excluded.** At a facet with 51 heavy edges and 246 ordinary edges, rule out (38,40,40,40,44,44). Separately, at 55 even squares the minimum directional incidence must be 7 or 9 in any hypothetical 683-edge graph. The finite checks are external to the Lean implications. Full A and existence remain open. [Paper](jsp-000102/phase83/paper.pdf) · [Checks and replay](jsp-000102/phase83/)

**New restrictions at 55 even squares.** A sharp Lean inequality counts separated groups of edits in a nearest odd-square labelling. With external finite checks, every hypothetical 683-edge graph at 55 even squares needs exactly 15 edits and has at least five even squares crossing each axis. A local matching test in profile (88,85⁷) leaves two chamber distributions. The full profile remains open. [Paper](jsp-000102/phase82/paper.pdf) · [Proofs and reproduction](jsp-000102/phase82/)

**At least 55 even squares.** Computer-assisted exclusions rule out 53 even squares in every hypothetical 683-edge graph. Lean proves a sharp bound on the number of edits required along one chosen direction. On a specific profile-A facet, an ordinary count of 38 forces all others to be at least 40. The finite threshold and matching results still use external hypotheses. Existence remains undecided. [Paper](jsp-000102/phase81/paper.pdf) · [Proofs and reproduction](jsp-000102/phase81/)

**A kernel proof for one Q8 parity class and new computational exclusions.** With 53 even squares and a minimum crossing count of nine, only the 18+26 split remains. Of 23 open spectra containing 38 on an A facet with 51 heavy and 246 ordinary edges, eleven remain. If 39 also occurs, only (38,39,41,42,43,43) remains. The large enumerations are external to Lean. The full A model returned UNKNOWN. [Paper](jsp-000102/phase80/paper.pdf) · [Proofs and reproduction](jsp-000102/phase80/)

**Three repair distances in the eight-cube.** A proof in Lean on physical edges gives the lower bound min(2τ, τ+16, 64) for any triple, where τ is the distance to odd parity on every square. Both numerical constants are individually sharp. Separate matching computations in (88,85⁷) exclude any column of 38 in a 298-edge facet with 51 heavy edges. The 683-edge question remains open. [Paper](jsp-000102/phase79/paper.pdf) · [Evidence and reproduction](jsp-000102/phase79/)

**Sharp three-cut bound.** On any eight-cube edge labelling, three cut repair costs sum to at least the smaller of twice the full cost and 33. A 665-edge square-free graph attains 33. Lean checks the example and the arithmetic. The full geometric proof is in the [paper](jsp-000102/phase78/paper.pdf). Five local count tuples in profile (88,85⁷) are excluded computationally. The extremal question remains open. [Scope and replay](jsp-000102/phase78/)

**Eight simultaneous weighted-face conditions.** Lean proves that every 683-edge square-free candidate can be translated so that every zero-side face reaches weight 1366. A 298-edge face reaches this threshold, but exact integer certificates exclude 683 at all its maximizing markings. Together with an earlier distance bound, a two-cut argument shows that at most one axis can admit a repair with three deletions. External enumeration reduces the (51,247,38) case in profile (88,85⁷) to 14 spectra. The unrestricted maximum remains 682 or 683. [Paper](jsp-000102/phase77/paper.pdf) · [Sources, trust boundaries and reproduction](jsp-000102/phase77/)

**Two deletions still give a sharp bound of 682.** A 683-edge square-free graph would need at least three deletions on every coordinate cut to make both shores odd on all their squares, even with unrestricted additions. A single Lean file proves this and verifies attainment. We also obtain new necessary conditions in profile (88,85⁷), and certify 247 optimizations around one 679-edge graph. The unrestricted maximum is still open. [Paper](jsp-000102/phase76/paper.pdf) · [Reproduction and scope](jsp-000102/phase76/)

**Earlier one-deletion bound.** Any square-free Q₈ graph has at most 682 edges if some cut has two shores that can be made odd on every square with arbitrary additions and at most one deletion in total. The bound is attained. Lean checks the entire argument using only the standard axioms. A mathematical supplement extends this to two deletions, without full Lean formalization. Separately, native enumeration excludes the (51,248,38) facet case in profile (88,85⁷). The unrestricted maximum is still 682 or 683. [Paper](jsp-000102/phase75/paper.pdf) · [Lean sources, evidence and scope](jsp-000102/phase75/)

**The 38-edge facet bound.** In profile (88,85⁷), any coordinate facet containing 51 heavy edges has at least 38 edges in each of its six other internal directions. This excludes all five former cases at 37. Full coverage uses native enumeration. Lean checks the implication from explicit premises, 335 physical residual certificates, and a separate parity reduction preserving the entire direction vector. The maximum remains 682 or 683. [Paper](jsp-000102/phase74/paper.pdf) · [Proof scope, Lean sources and replay](jsp-000102/phase74/)

**Previous facet bound.** In profile (88,85⁷), when an ordinary cut leaves 51 heavy edges on one side, each other ordinary count on that side is at least 37. If the ordinary total is 248 the bound is 38. At equality 37 the heavy gaps split 6+7 and only five numerical cases remain. The Lean theorem takes explicit enumeration inputs. The release includes 661 local LRAT certificates, a complete native six-cube census at 130 edges and the limits of independent replay. [Paper (PDF)](jsp-000102/phase73/paper.pdf) · [Code, evidence and assumptions](jsp-000102/phase73/README.md)

**Finite eight-cube result.** In profile (88,85⁷), every side of every ordinary cut contains 37–51 edges of the 88-edge direction. At 51, adding any missing edge of that direction completes a square locally. The previous twelve-hole branch is excluded. Two independent scans support the explicit enumeration inputs of the Lean theorem. The eight-cube maximum remains 682 or 683. [Previous paper (PDF)](jsp-000102/phase72/paper.pdf) · [Proofs and replay instructions](jsp-000102/phase72/README.md) · [Sharp seven-cube results](jsp-000102/phase71/README.md)

</details>

## Reproduce

From the repository root, Python alone can check Minamoto's 682-edge example. The checker reports 301 squares containing one edge, 1,491 containing three, and zero four-cycles among all 1,792 squares. The tests also add the edge {0, 8} and find five four-cycles. [Witness source](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json)

~~~sh
python3 -B verification/verify.py verification/q8_odd_square_682.json --edges 682
python3 -B verification/check_tests.py
~~~

To run the two standalone Lean checks, use Lean 4.19.0 with its standard library.

~~~sh
python3 -B lean4/replay.py
lean -j 1 jsp-000102/phase55/window/Physical96.lean
~~~

The replay for the density paper uses Linux or WSL, Python 3.12, NumPy, g++ with C++20, and an x86-64 CPU supporting the BMI2 instructions used by the enumerators. The fetch step retrieves and verifies the pinned external inputs. To run only the eight-dimensional region search, use the finite suite.

~~~sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install numpy==2.4.4
python3 -B tools/reproduce.py replay --suite all --fetch --lean "$(command -v lean)"
# Eight-dimensional region search only
python3 -B tools/reproduce.py replay --suite finite --fetch
~~~

A clean replay fetched all 31 pinned external inputs, checked 145 runtime digests, and passed all 16 commands in 93.19 seconds elapsed (86.29 Linux CPU seconds). [Public replay receipt](tools/portable-test.json) · [Portable instructions](tools/README.md)

An earlier reconstruction from the project's archival supplements ran all 16 checks in 169.19 Linux CPU seconds and 216.07 seconds of wall time. Windows Lean contributed to wall time only. The author catalogue's completeness is an upstream theorem. The paper describes which new searches were repeated with a separate implementation. [Archival run receipt](evidence/archival-replay.json) · [Input provenance and licenses](THIRD_PARTY.md)

To rebuild the PDF from the manuscript, install Pandoc and XeLaTeX with the Latin Modern fonts and run `python3 paper/build_pdf.py`.

## Citation and licensing

Please cite **yicheng qiao, *Local restrictions and edge density in square-free hypercubes* (2026), version 1.0.0**. Credit Zhou et al. for their covering theorem, certificates and eight-dimensional upper bound, and Minamoto for the published witness and odd-square result. The original software is distributed under MIT and the manuscript under CC BY 4.0. Third-party materials retain their own terms. [Citation metadata](CITATION.cff) · [MIT license](LICENSE) · [Manuscript license](paper/LICENSE.md) · [Third-party notices](THIRD_PARTY.md)
