# Six free directions around the 682-edge example and nested seven-cube constructions

Let S be the labelled 682-edge graph whose direction counts, in bit order, are
85, 88, 85, 85, 85, 85, 85, 84. Its square-occupancy histogram is
(0,295,12,1485,0). The sorted two-column edge list, using LF line endings, has
SHA-256 `971ef59ed01404e435c44c0b47cf110f7ba0742dbcac94f9538b1c20615fa0b9`.
It agrees with the earlier physical witness in [stage 64](../../phase64/layers/control.edges).

**Theorem.** Given any two of the eight directions, require only that every
S-edge in those directions remain present. All other edges of Q8, including
new edges in both specified directions, are free. The largest square-free
graph satisfying these conditions has exactly 682 edges. Consequently every
683-edge square-free graph must delete at least one S-edge in each of at
least seven distinct directions. Cube isometries carry the statement to
every copy of S. The same upper bound holds for every direction profile.

For a certificate assign nonnegative integer prices to coordinate faces.
A face of dimension d=2,3,4,5,6 has at most 3,9,24,56,132 selected edges,
respectively. These established extremal bounds are inputs; Table 1 of
[Zhou's seven-cube paper](https://arxiv.org/abs/2611.27284) lists them.
Sum the priced face inequalities and give each edge its remaining objective
coefficient out of 1,000,000. A compulsory edge contributes its coefficient,
including a negative coefficient. A free edge contributes at most the positive
part. No expected value, floating-point tolerance or density assumption enters
this computation. In the 28 choices of directions the resulting numerators range
from **682,000,040 to 682,000,109**. Integrality and the witness S finish the proof.
For the narrower problem freezing the two columns exactly, the 28 independent
prices in the other table have numerators from 682,000,067 to 682,000,133.
All positively priced faces in both tables attain their cited bound on S.
The earlier stage 23 calculation (build archive) treats two named
seeds and a different edit condition.

`prices.py` reads conventional edge indices and checks both integer tables.
`dual_audit.py` independently rebuilds each priced face at its physical
lower vertex, uses the sparse code 8·vertex+axis, and checks the signed
objective difference from S. The latter confirms all 19,413 nonzero prices
for compulsory edges and the other 17,991 prices for frozen directions.

## Independent replacement of the two seven-cube layers

The initial pairs are the two 299-edge layers of S and the 298+300 pair in
[stage 66](../../phase66/construction/alternate.edges). Fix an internal
six-dimensional facet of either seven-cube. Substitute a six-cube from
physical data for its opposite facet, applying every six-axis permutation
giving the required six labelled column counts, and each of 64 translations.
For two fixed facets the permissible connecting vertices are exactly
independent sets of their common graph. König's theorem gives the maximum
as 64 minus the common matching number. Where this permits the original
seventh column count, take the two extremal minimum covers determined by
alternating paths from the two shores. Trim surplus vertices in the two
orders in the code. This permits all horizontal direction columns to
change under internal replacement. Other minimum covers and other donors
can produce additional seven-cubes.

All 14 internal facet anchors per shore were used. For each required
six-column multiset, retain at most 1,024 distinct eligible labelled donors
from the comparison data (seed 670039, C++ libstdc++ shuffling). There are
103,677,440 internal isometry trials and 2,471 with enough connectors.
The compressed resulting four banks permit replay independently of the
sampling implementation. A row of the uncompressed binary file consists
of the one-byte bank ID, one freshness bit stored in a byte, then 128 incidence
bytes in vertex order. The uncompressed SHA-256 is
`d310447597a6f3f95de18a8da5ca9d9f493f86117b4437d6c47a7024b65e759d`.

| Layer bank | Labelled layers | Layers with a signature absent from all references | Distinct such signatures |
|---|---:|---:|---:|
| First 299 | 908 | 883 | 877 |
| Second 299 | 43 | 38 | 38 |
| 298 | 608 | 607 | 606 |
| 300 | 89 | 85 | 84 |

The 14,247 labelled comparison entries include the 14,147 prior entries
representing 11,244 historical isometry classes, all 96 facets of the six
stage-64 edge lists, and the four anchor words. For each direction record
its edge count and the two unordered multisets of **whole-graph** vertex
degrees on the two sides. Sort the seven direction records. An absent
signature proves nonisometry to every reference. A signature hit is only
a necessary condition for isometry. Distinct signatures within one bank
give lower bounds on its number of isometry classes. `independent.py`
rechecks all 1,648 labelled layers for squares, reconstructs their individual
freshness markers, and independently counts relative placements with multiplicity.

For every ordered pair in its corresponding two banks we ran every relative
axis permutation yielding six horizontal counts 85 and one 88, and every one
of its 128 translations. Given actual shores A,B the maximum number of
crossings is 128−ν(A∩B). Thus matching at most 43 would suffice. The table
gives the exact minima over the specified banks; placements include repetitions
due to stabilizers and labelled input choices.

| Layer weights | Number of proven outside-reference shores | Placements | Minimum matching | Maximum Q8 edges |
|---|---:|---:|---:|---:|
| 299+299 | 0 | 768,000 | 44 | 682 |
| 299+299 | 1 | 32,962,560 | 46 | 680 |
| 299+299 | 2 | 206,155,776 | 48 | 678 |
| 298+300 | 0 | 73,728 | 47 | 679 |
| 298+300 | 1 | 46,319,616 | 47 | 679 |
| 298+300 | 2 | 950,999,040 | 49 | 677 |

The complete outer scan covers **1,237,278,720** placements. The deposit includes
four actual Q8 edge lists from the 299+299 banks. With one proven outside
shore the 680-edge witness has zero squares; its 683-edge A completion in
the deposit has seven. With both shores proven outside the 678-edge witness
has zero squares; its 683-edge A completion has ten. The chosen 85-site
completions were formed greedily, so these last two counts are attainable
values rather than minima. `verify.py` independently reconstructs all six
matching minima witnesses as physical edge lists, exhibits a matching and a
complementary independent set of total size 128, and counts every one of the
1,792 squares of each Q8. The global 683 question is open in this work.

## Direct finite checks

Splitting any Q8 into Qr×Q(8−r) and freezing all edges in the second factor
produces a smaller independent-set problem for each edge of Qr. Its
conflict graph in Q(8−r) is the intersection of the two fixed slices at
the ends. The remaining restrictions are the ordinary squares of Qr at
each site of Q(8−r). When the maximizing independent sets complete such
a square, branch on forbidding each of its four members. For several
violated squares one can also charge a unit apiece if their four member
sites are disjoint as physical edges and, in each channel, one maximum
matching simultaneously avoids **all** its charged sites. Then each absent
charged member consumes a distinct unit beyond the compulsory matched
vertex cover. The deletion test in `columns.py` checks this simultaneous
avoidance exactly. A budgeted branch keeps its valid upper bound.

For S this direct computation proves exact maximum 682 in every one of the
56 five-free-direction boards. It visits 1,263 nodes and uses only physical
matchings and squares. The corresponding three- and four-free-direction
tests also close. On the six-free-direction trial, 1,000 nodes per board
gave upper bounds 685–696; the integer prices above settle all 28.
As a small explicit example, the independent two-column test freezes
everything except coordinates 1 and 7. The four separate maxima are
45,43,41,44. At their simultaneous total 683, six-bit site 19 forces
all four edges of one square. The table records all four sets of forced
coordinates. For each of the 28 direction pairs, freezing the other six
columns of the new 680 witness gives exact optimum 680. The same statement
with 678 holds for the witness with both shores proven outside.

## Offline replay and resources

Run in this directory with Python 3.10+.

```sh
python3 -B replay.py
python3 -B search.py --pool
python3 -B search.py
python3 -B independent.py
```

The first command takes only this directory and the standard library.
It rechecks physical witnesses, both integer duals, the two-column tests,
and the five-column computation. It took 0.94 CPU seconds, 1.55 seconds
wall, peak 23,568 KiB under WSL. The second command needs Linux/WSL and
G++20; in an isolated directory containing just `nested-banks.gz`,
`search.json`, `search.py`, `nested.cpp`, and `matching.hpp`, it repeated
all outer placements in 11.730 CPU seconds (12.739 wall, peak 203,776 KiB,
including compilation). The third and fourth commands additionally use the
prior gallery reconstruction described in [stage 64](../../phase64/layers/README.md),
its six physical edge lists, and the stage-66 alternate edge list. The nested
construction plus outer scan originally used 15.685 CPU seconds (16.754 wall,
peak 201,508 KiB). Compilation is included. The independent gallery audit
took 0.925 CPU seconds. The two price generators used 19.310 and 6.606 CPU
seconds respectively; their verified inequalities use only integer
arithmetic on replay. Optional regeneration uses SciPy/HiGHS with one
solver thread, via `prices.py --generate` and `prices.py --keep --generate`.
The latter resumes from an existing file and limits each fresh generation
call to approximately 19 CPU seconds. To regenerate from scratch use a
separate working copy and omit the generated table there.

All stored search trials were local. The principal additional trials were
the 24- and 128-donor pilots (1.819 and 2.541 CPU seconds), the six-column
matching-only ceiling (9.123 CPU seconds), and the three-board preliminary
compulsory-edge LP (3.16 CPU seconds). `search.json` records each anchor's
available/sample counts. `independent.json`, `physical.json`,
`dual-audit.json`, and the two compressed price tables give the
machine-readable evidence.
