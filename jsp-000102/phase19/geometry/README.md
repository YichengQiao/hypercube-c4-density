# Compatibility of the 100-edge six-facets

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

Every ordinary square-free seven-cube has **P₇ ≥ 6,754,499,280,789,180**. If exactly three of its six-facets are old 100-edge graphs, every other six-facet has P₆ ≥ 560,000,000,000,002. If exactly two are old 100-edge graphs, at most three further facets can have a price below that threshold. These geometric restrictions improve the previous ordinary floor of 6,441,423,960,922,314. The remaining limiting row in the calculation has exactly two old 128-edge facets. [Case ledger](final.json)

The prices are the phase-16 integer scores, with four-face cost capped at C = 80,000,000,000,000. In particular P₆ is twice the sum over 60 coordinate four-faces, and P₇ is the sum over 14 coordinate six-facets and a multiple of six. The complete phase-18 enumeration through 7C gives six old isometry classes below 5C plus four intermediate classes with 100 edges. The 25,920 labelled old 100-edge graphs all have price s = 222,864,942,475,072. The 51,840 labelled intermediate graphs have minimum D = 524,802,648,499,736. Every graph above this window has price at least E = 7C + 2. An ordinary seven-cube is one outside the three previously classified 288-edge near classes. [Input catalogue and scope](../../phase18/geometry/README.md)

## Exactly three old 100-edge facets

Put one of the marked facets at the bottom and take its graph to one of the three orbit representatives. For three distinct normals any marked facet may be the bottom. If two marked facets are opposite, use the third facet as the bottom. In each case the other two are transverse to the bottom. For each prescribed side position try every labelled old graph whose five-dimensional trace agrees with the bottom. The choices must agree on the whole common face. Reject any complete coordinate square within the union of the marked words. All 2,430 compatible anchored triples passed this last check. This procedure takes a superset of extendible marked boards, which suffices for a lower bound. Triple enumeration (archive `phase19/geometry/triples.py`)

Number position 2i+b by its normal i and side b. Normalize the marked positions by a signed coordinate permutation. For three different normals use positions (8,10,12). Their stabilizer permutes the four free axes, independently translates their four bits, and permutes the three marked normals. For the opposite pair use (10,12,13). Its stabilizer permutes and translates the five free coordinates and interchanges the sides of the doubled normal. The code expands complete group orbits by translations and adjacent transpositions and retains the least physical edge mask in each orbit. Orbit traversal (archive `phase19/geometry/quotient.cpp`)

| Prescribed positions | Anchored triples | Unique normalized seeds | Labelled masks at those positions | Marked isometry classes |
|---|---:|---:|---:|---:|
| (8,10,12) | 972 | 972 | 139,968 | 74 |
| (10,12,13) | 1,458 | 1,296 | 2,099,520 | 314 |

For each representative and each of its eleven unspecified facets, restrict both the known-edge mask and the selected bits to that six-cube. Test all 51,840 labelled intermediate graphs on the resulting prescribed bits. In all 4,268 tests there is no compatible intermediate graph. When exactly three facets are old, each of the remaining eleven therefore costs at least E. The resulting floor is 3s + 11E = 6,828,594,827,425,238, hence **P₇ ≥ 6,828,594,827,425,242** after rounding. On the opposite-pair stratum the physical partial four-face bounds and the same per-facet floor already sum to at least 31,401,985,365,406,862 before rounding. All marked classes (archive `phase19/geometry/triples.json`) · Full-mask compatibility (archive `phase19/geometry/extend.py`) · Facet prices (archive `phase19/geometry/extend.json`)

## Exactly two old 100-edge facets

For opposite marked facets fix any of the three bottom representatives and any of the 25,920-labelled tops. On each transverse side the two opposite ordered five-traces are known. Index the intermediate labels by their ordered bottom and top traces. The index returns the least compatible price or E if empty. Among 77,760 anchored pairs, 76,950 have zero possible intermediate positions, 648 have one and 162 have two. Minimizing the sum of independent facet prices gives **7,095,335,181,949,636** before rounding.

For adjacent marked facets fix the bottom as before. Try all twelve transverse positions and every old graph whose near five-face matches the bottom. There are 324 possibilities. In each of the other twelve six-facets form the restricted known mask and test all intermediate labels. Of the 324 anchored pairs, 108 allow two intermediate positions and 216 allow three. The independent price sum is at least **7,060,137,830,449,370** before rounding. Allowing all locally compatible positions to attain their individual minima can only reduce these sums. Pair tests and histograms (archive `phase19/geometry/pair.json`) · Reconstruction (archive `phase19/geometry/pair.py`)

## Seven-dimensional consequence and replay

For h expensive facets, with expensive meaning P₆ ≥ M = 583,326,475,086,960, the exactly-two old 100-edge case has lower bound 2s + mD + (12−h−m)E + hM, where m = min(3,12−h). The exactly-three old 100-edge case has lower bound 3s + (11−h)E + hM. Take the maximum of these bounds and the applicable partial four-face floors. Finally take the minimum over the complete inherited ordinary-facet stratification and round every row upwards to a multiple of six. For all ordinary seven-cubes the result is at least

```
6,754,499,280,789,180 + 23,326,475,086,956 · min(h,6).
```

The 304 marked classes for two old 128-edge facets were also repriced using physically prescribed four-face bits. Their least conditional lower bound is 6,754,499,280,789,176 before rounding. Attainability of that relaxed value is open here. The finite score inequalities do not decide the 683-edge question or determine the limiting extremal density. [Preceding stratification](../../phase18/geometry/final.json) · Integer transfer (archive `phase19/geometry/final.py`)

Use Linux or WSL with Python 3.11 or later and a C++20 compiler. Keep the project directory layout. The following commands check deterministic fields, including all representative masks and conditional lower bounds.

```sh
python3 -B triples.py
python3 -B extend.py
python3 -B pair.py
python3 -B final.py
```

The archived runs used 3.58, 0.44, 2.58 and 0.003 CPU seconds respectively. The first figure includes compilation and both orbit traversals. Earlier catalogue construction and earlier case proofs are dependencies and their run times are reported separately.
