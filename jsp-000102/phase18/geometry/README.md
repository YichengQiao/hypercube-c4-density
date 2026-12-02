# The six-cube price catalogue up to 7C

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

Let C = 80,000,000,000,000. Of all square-free six-cubes, exactly ten cube-isometry classes satisfy **P₆ ≤ 7C**. Their orbits contain 80,832 labelled graphs. Six classes were already known below 5C. The inclusive 6C catalogue has exactly those same six classes. Four additional classes appear before 7C. They all have 100 edges.

| New price | Labelled orbit size | Five-facet edge counts |
|---:|---:|---|
| 524,802,648,499,736 | 23,040 | 41, 42 |
| 524,802,648,499,736 | 11,520 | 41, 42 |
| 524,802,648,499,738 | 11,520 | 40, 41, 42 |
| 524,802,648,499,738 | 5,760 | 40, 41, 42 |

The smallest price outside the original six classes is therefore **D = 524,802,648,499,736**. Outside all ten classes the price is at least **E = 560,000,000,000,002**, since P₆ is an even integer. Every seven-cube outside the three previous 288-edge near-minimizing classes has price at least **J = 6,441,423,960,922,314**. More precisely it pays J plus 58,523,826,587,220 times the smaller of six and the number of its six-facets of price at least 583,326,475,086,960. [Six-cube masks and multiplicities](summary-7c.json) · [Seven-cube case ledger](final.json)

## Definitions and coverage of the inclusive catalogue

P₄ is the pinned, rounded-down four-face residual capped at C. For d≥5, P_d is the sum of P_(d−1) over the 2d coordinate facets. In particular P₆ is twice the sum of the 60 physical four-face costs. The inputs are the 217,744 labelled below-cap four-cubes and the complete list of five-cubes with P₅<C. The latter expands to 137,008 labelled five-cubes from 91 isometry classes; their minimum price is 1,076,338,908. The earlier below-5C six-cube catalogue is used as an output cross-check. Completeness of the four- and five-face input catalogues is inherited. Earlier construction and data (archive `phase16/lift_audit/FIVE-CAP.md`) · [Five-face representatives](../../phase16/lift/five.json)

Call a five-facet low if P₅<C. The positivity of the minimum P₅ means that a six-cube of price at most mC has at most m−1 nonlow facets, including when its price equals mC. Thus at 6C at least seven of its twelve five-facets are low, and at 7C at least six are low. Split the twelve facets into the six opposite pairs. The proof treats the number of pairs whose two members are low.

* **Two or more low opposite pairs.** Fix the cheapest face among the low opposite pairs to a representative. Place its partner as the top. Try every other normal for which both sides can be low. The side traces prescribe both matching halves and the two five-faces of the top along that normal. Looking up all agreeing affordable labelled graphs covers every possible top; all six-cube edges are then assigned. The verifier uses the preceding double-pair brancher with all five transverse directions allowed and the strict integer cutoff set to mC+1. It retains the inherited source hash and asserts the exact source substitutions used. Among 35,928 distinct tested boards, 17 marked placements pass at 6C and 23 at 7C. [Specialization](six.py) · [7C double-pair receipt](two-7c.json)
* **Exactly one low opposite pair.** Normalize its cheaper member as the bottom. At 6C every other axis must contribute exactly one low side. At 7C either four or five of the remaining axes contribute one low side. If b such sides are prescribed, then the other 10−b transverse facets cost at least C each. Thus the bottom, top and b designated sides together cost at most (m−10+b)C. The verifier enumerates both possible sides and all matching labelled five-cubes for each axis. Their common four-face edge assignments and matching bits must agree. The b selected sides specify the matching at all but 2^(5−b) vertices. Fill every remaining bit and test matching independence in the intersection of the horizontal graphs, which excludes exactly the crossing squares. Recount the actual low facets, then sum the actual costs using the 20 four-faces in the horizontal layers and the 40 crossing four-faces. At 7C, 659 feasible candidates with the required pair count reached this last price check; none qualified. [Physical matching enumerator](onepair.cpp) · [7C receipt](one-7c.json)
* **No low opposite pair.** Only the 7C window permits this case. Each axis then contributes exactly one low facet. Fix a cheapest one as a representative and try both signs on every other axis. All six designated prices together cost at most C, since their six opposites each cost at least C. The chosen facets leave exactly six unknown edges: the incident edges at the vertex opposite all six fixed sides. All 64 fillings are allowed in the enumeration. Assignment agreement, every square, the actual low-facet count, and the original score filter the candidates. Of 227 consistent partials, 5,862 tested completions were square-free with one low facet per axis; none had price at most 7C. [Enumerator](seven_cut.py) · [Receipt](zero-7c.json)

For every surviving marked placement the summary recomputes P₆ from its 60 four-faces, verifies all squares, counts low opposite pairs and expands its full isometry orbit. The six previous entries agree with the preceding independent catalogue, including labelled orbit sizes. All four new orbit representatives have exactly three low opposite pairs.

## From six to seven dimensions

An old inexpensive six-face has P₆<5C, so it lies in the original group of six classes. Its edge count is 12, 100 or 128. The possible five-face edge counts for the three old families are respectively {5}, {41,42}, and {52,56}. All four intermediate classes in the table above have five-face counts disjoint from those of the old 12- and 128-edge families. Two nonparallel six-facets of a physical seven-cube have the same five-face at their intersection. Consequently an intermediate class can coexist with an old 12- or 128-edge facet only opposite it.

In particular, with exactly two old inexpensive facets including a 12- or 128-edge one, no intermediate class can occur. If both old facets are of that same family, an intermediate face cannot be opposite to both. If the other old facet is from a different family, the two old facets must themselves be opposite. Thus each of the other twelve facets costs at least E. For two old 100-edge facets D applies. With exactly three old facets they have a single family. The 12-edge family has the inherited lower bound 38,800,258,695,796,600. For the 128-edge family we repeated both geometric tests up to the inclusive threshold **7,000,000,000,000,002**. The eight distinct-normal charts yielded only eight marked graphs in the window, each with six old inexpensive facets. On the 22 opposite-pair charts the independent single-bit searches visited 190 nodes and their four hits belonged to the previous 288-edge catalogue. Thus no exactly-three graph in that family lies in this window. Three-facet algorithm and normalization (archive `phase17/four/README.md`) · Distinct normals (archive `phase18/geometry/single-three-7000000000000002.json`) · Opposite pair (archive `phase18/geometry/opposite-three-7000000000000002.json`)

For three old 100-edge facets let s = 222,864,942,475,072 be the smallest price of an old facet in this family. Their baseline total is 11D+3s. Rounding up to a multiple of six gives J. The ledger checks that the other ordinary strata give at least J, including the exactly-four minimum 13,435,171,675,415,178 and the fact that all graphs with five or more old facets are the three near classes. Earlier full stratification (archive `phase17/triples/README.md`)

For the additional charge let h count six-facets with P₆ ≥ M = 583,326,475,086,960. Each near seven-cube has eight such facets. Its eight costs are equal within each near class and their three values are M, M+18 and M+24. For a stratum with r inexpensive facets costing at least S in total and baseline F for each other facet, the refined elementary lower bound is S+(14−r−h)F+hM. Take the larger of this value and any applicable earlier partial-price or exact-stratum bound, then round upward to a multiple of six. For all 0≤h≤14−r the ledger checks the result is at least

```
J + 58,523,826,587,220 · min(h,6).
```

The three-near classes are excluded from this assertion. Its use when counting a particular subset of expensive intersections follows by monotonicity. Exact integer calibration and every case (archive `phase18/geometry/final.py`)

## Six near facets in eight dimensions

Fix a near seven-facet as the bottom and the lowest-indexed chosen transverse near side. Enumerate four further positions to complete a marked six-subset, including the optional parallel top. Require all specified edge assignments to agree. The 252 square-free assignments all specify the full 1,024-bit eight-cube. Deduplication gives twelve normalized words, each with 640 edges and exactly eight near facets. The minimum true P₈ on the stratum with six or more near facets is 178,396,325,580,780,288. Every completed word was scored both by its sixteen seven-faces and by 24 times the sum over its 1,120 four-faces. This enumeration supplies the high-multiplicity branch of the independent eight-dimensional transfer. Receipt (archive `phase18/geometry/sixnear.json`) · Eight-dimensional contact proof (archive `phase18/contact/MANUSCRIPT.md`)

## Replay and scope

From this directory use Linux or WSL, Python 3.11+ and g++ with C++20 and BMI2. Python's standard library suffices for the geometry and integer arithmetic. The double-pair branches read the pinned previous project sources; keep the folder layout. These commands check deterministic fields without initiating an optimization fit.

```sh
python3 -B six.py one
python3 -B six.py two
python3 -B six.py summary
python3 -B seven_cut.py zero
python3 -B seven_cut.py one
python3 -B seven_cut.py two
python3 -B seven_cut.py summary
python3 -B three.py single 7000000000000002
python3 -B three.py opposite 7000000000000002
python3 -B sixnear.py
python3 -B transfer.py
python3 -B final.py
```

The three 7C branches used 2.39, 6.31 and 11.24 CPU seconds, with another 2.37 seconds for direct rescoring and orbit checks. The two 7-dimensional threshold tests used 51.49 and 0.90 CPU seconds. The eight-cube six-subset verification used 5.08 CPU seconds. Temporary programs are compiled locally. The 6C and 6,000,000,000,000,000 seven-face receipts preserve earlier, weaker results. To regenerate the dependencies of the optional earlier transfer from source, also run `python3 -B three.py single` and `python3 -B three.py opposite`.

An exploratory pair-pricing pass recorded 304 normalized 128-edge facet pairs; 293 were excluded by individual four-face minima at its original threshold. Six exploratory LP witnesses for the remaining templates were saved. Their fits used about 281 CPU seconds, dominated by two adjacent cases. These witnesses do not enter the catalogue or final J ledger. The work here establishes finite score inequalities. The 7C list gives no classification of more expensive six-cubes, and the finite eight-dimensional edge extremum and the half-density conjecture remain open.
