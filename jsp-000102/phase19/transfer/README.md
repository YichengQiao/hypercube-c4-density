# Near seven-facets and a rooted six-face moment

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

For every square-free subgraph of every hypercube of dimension at least eight, the mean P₇ of a uniformly sampled seven-face is at least **13,059,554,102,320,761 / 2**. As the dimension tends to infinity, the lower limit of this mean is at least **8,817,875,711,764,062,931,407,757,118,493 / 1,315,450,455,030,382**, approximately 6.703312677451165 × 10¹⁵. Both are lower bounds on a face score. The second bound uses only expensive rooted contacts. The phase-19 stability calculation combines cheap and expensive rooted contacts with edge counts and gives a stronger asymptotic estimate. [Exact one-contact arithmetic](mean.json) · Joint calculation (archive `phase19/stability/joint.json`)

## Finite eight-cube table

The price P₇ is six times the sum of the pinned phase-16 prices on the 280 four-faces. P₈ is the sum of P₇ over sixteen facets. Call a seven-face near if it is one of the three previously classified 288-edge seven-cubes, whose six low six-facets have 128 edges. Its other eight six-facets have 120 edges and price at least 583,326,475,086,960. The three near facets' multisets of fourteen prices are directly recounted from the four-face assignments. There are three isometry classes of 120-edge traces in this statement. In what follows, an expensive trace means a member of these three particular classes.

| Exact number K of near facets | Arrangement | Lower bound on P₈ |
|---:|---|---:|
| 0 | All ordinary | 108,071,988,492,626,880 |
| 1 | | 106,274,210,655,596,484 |
| 2 | Adjacent, common cheap trace | 104,476,432,818,566,088 |
| 2 | Adjacent, common expensive trace | 110,942,784,183,657,288 |
| 2 | Opposite | 110,989,437,133,831,200 |
| 3 | All arrangements | 110,571,357,711,717,984 |
| 4 | All arrangements | 110,546,885,775,035,472 |
| 5 | All arrangements | 127,809,122,245,039,758 |
| 8 | Four opposite pairs | 178,396,325,580,780,288 |

The six-mark enumeration fixes all 1,024 bits. All twelve resulting words actually have precisely eight near facets and 640 edges. Their 28 unordered pairs consist of 24 cheap adjacent pairs and four opposite ones. Thus K cannot equal 6 or 7. The earlier direct pricing of these twelve words supplies the last row. Marked cases and witnesses (archive `phase19/transfer/marked.json`) · [Opposite pairs](opposite.json) · [Refinement by three kinds of pairs](features.json) · [All twelve words and positions](classes.json) · Earlier direct scores (archive `phase18/geometry/sixnear.json`)

For one marked near facet, and for at least two with a transverse pair, the phase-18 physical enumerator fixes a distinguished bottom, the first chosen transverse side and all compatible companions. It imposes consistency on every shared edge and rejects a fully selected square. Each six-face is then constrained by the actual bits on its pinned five-face traces. Its feasible alternatives come from the complete phase-18 seven-times-cap catalogue. A fully assigned face is priced directly. For an opposite pair, try all 26,880 labelled tops for each of the three normalized bottoms. Index the possible side labels by the ordered physical five-face traces from bottom and top. Checking each unspecified ordinary seven-facet independently relaxes the simultaneous extension conditions and thus yields a lower bound. Geometric enumerator (archive `phase18/contact/contacts.py`) · [Original six-face catalogue](../../phase18/geometry/summary-7c.json) · Updated pricing (archive `phase19/transfer/contact.py`)

On an ordinary seven-facet enumerate its chosen old six-facets and their edge-count families. Two distinct old families may coexist only in opposite positions. For three old faces the family is common; four old faces must all have 128 edges. For a single old 12- or 128-edge face an intermediate price is possible only on its opposite facet. For exactly two old 100-edge faces permit at most three intermediate prices, or at most two if they are opposite. No further intermediate price is possible with three old faces. All other unchosen facets cost at least 560,000,000,000,002. Each trial allocation also pays its previously proved stratum floor for the minimum number of explicitly expensive facets. Minimization over this relaxation, followed by upward rounding to a multiple of six on each ordinary seven-facet, gives the table. The 96 adjacent two-face boards are available individually with 1,024-bit fixed masks, selected bits and the sixteen separate charges. [Ordinary seven-face ledger](../geometry/final.json) · 96 adjacent pairs (archive `phase19/transfer/boards.json`)

## Expensive-trace capacity and exact five-mark enumeration

Every square-free seven-cube has at most **eight** expensive traces. The three contributing six-dimensional orbits have 3,840, 7,680 and 3,840 labelled members. Put one marked face at the bottom and normalize it to its orbit representative. Any set of at least three marked facets has a transverse marked side. Choose the least indexed such side, look up every other transverse side by its common trace with the bottom, and look up a possible top by its common trace with the chosen side. Intersect all choices on known bits and reject any completely selected square. The branch count upper bound is the number of already chosen positions plus the number of remaining nonempty domains. Taking every unspecified edge absent gives a physical witness at the maximal depth. Each root reaches maximum eight. Brancher (archive `phase19/transfer/degree.py`) · [Separate witnesses and node counts](degree.json)

The exact five-mark pass permits every possible five-subset by the same anchoring. Among 585 anchored placements 225 specify the whole graph and 360 leave eight bits. Removing duplicates leaves 375 partial words and 92,175 binary completions. Direct tests for all squares leave 23,395 distinct complete words in these rooted coordinates. Every seven-cube with at least five expensive traces has a representative in this list. The counts are of normalized words and need not count global isometry classes. For each surviving word, sum all 280 physical four-face prices and multiply by six. The table groups the **exact minima** by expensive count e and old 128-edge count c. Each minimum has an explicit representative. Enumeration and checks (archive `phase19/transfer/many.py`) · Physical integer price kernel (archive `phase19/transfer/score.cpp`) · [Minimizers](many-5.json)

| e | c | Near | Exact minimum P₇ |
|---:|---:|---|---:|
| 5 | 0 | No | 18,594,935,985,968,430 |
| 5 | 1 | No | 17,696,946,718,073,892 |
| 5 | 2 | No | 17,066,338,735,043,760 |
| 5 | 3 | No | 11,358,236,476,006,326 |
| 8 | 0 | No | 17,529,431,054,534,400 |
| 8 | 6 | Yes | 4,770,109,643,063,136 |

## Cross-dimensional averaging

Choose a uniform coordinate eight-face and let T count pairs of adjacent near facets with an expensive common six-face. Choose a uniform coordinate six-face in dimension n and let I indicate one of the three expensive trace classes. There are m=n−6 extensions to a seven-face. Let t count the near ones and put q=E I. The capacity bound above gives q≤8/14 by first sampling a seven-face and then one of its facets. Since each near seven-face has eight expensive and six cheap traces, incidence sampling gives

```
E[I t/m] = (8/14) Pr[a seven-face is near] = E[K]/28.
E[T]/112 = E[I t(t−1)] / (m(m−1)).
```

The second identity counts the 112 choices of a six-face inside an eight-face. Its two extensions inside that eight-face give the unique pair of seven-facets meeting there. By Cauchy–Schwarz, in the limit E[T] ≥ (E[K])²/(7q) + o(1), hence E[T] ≥ (E[K])²/4 + o(1). The formula is valid along arbitrarily varying graphs and moment subsequences. If q=0 all marked incidences on that root class vanish and the incidence formula forces E[K]=0.

The exact finite table with the expensive pair count retained verifies P₈ ≥ A − aK + bT for A=108,071,988,492,626,880, a=1,797,777,837,030,396 and b=3,946,351,365,091,146. Completing the square in E[K] proves the stated asymptotic bound. For finite n the integer inequality t(t−1)≥2j t−j(j+1) holds for each integer j≥0. Mix the two consecutive integers bracketing (m−1)a/(8b) with that exact mean. Their coefficients of E[K] cancel the linear price term, and q≤4/7 controls the constant loss. Each seven-face is in equally many eight-faces, so dividing E[P₈] by sixteen gives the asserted E[P₇]. Exact finite and limiting fractions (archive `phase19/transfer/mean.py`)

## Replay and scope

Run in Linux or WSL with Python 3.11 or later, retaining the project directory structure. The five-mark cost verifier compiles a temporary C++20 binary and uses the BMI2 instruction set.

```sh
python3 -B contact.py marked
python3 -B contact.py opposite
python3 -B contact.py features
python3 -B contact.py boards
python3 -B classes.py
python3 -B degree.py
python3 -B many.py 5
python3 -B mean.py
```

The archived initial runs took about 7.85 and 5.41 CPU seconds for the two main price enumerations, 8.55 and 9.23 seconds for the detailed contact tables, 4.16 seconds for the twelve eight-cubes, 0.43 seconds for the capacity and 3.22 seconds for the five-mark classification with compilation. These computations use the previous finite input catalogues and their attributed upstream inputs. They do not settle the eight-dimensional 683-edge decision or the limiting one-half conjecture.
