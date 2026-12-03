# Physical controls for the two 40-column cases

The two near spectra can occur in square-free eight-cube graphs with
seven of the eight target column counts. Fix the cut axis as 7 and the
distinguished axis as 6. Write q for the near counts on axes 0 through 5.
The two facets have 297 and 301 edges and respective profiles
(q,51) and (85−q,37). The resulting global profile is
(85,85,85,85,85,85,88,s).

| Index | q | Near cores | Distinct completions | Far labels | Relative placements tested | Maximum s in this sample | Graph edges |
|---:|:---|---:|---:|---:|---:|---:|---:|
| 1 | 38,40,40,41,43,44 | 96 | 130 | 128 | 4,259,840 | 77 | 675 |
| 3 | 38,40,40,42,43,43 | 66 | 216 | 99 | 10,948,608 | 76 | 674 |

Both controls have 13 missing distinguished edges in the near facet.
The outer column falls short of 85 by eight or nine edges. These are
positive controls for local realizability. The optimization is confined
to the near samples, far labels and placements specified here.

## Independent check of the graphs

Run `python3 -B build.py` here. Only Python and `witness.json` are
needed. In each seven-word array, bit j of word d denotes the edge
with lower endpoint obtained by inserting a zero in bit position d
of j. Add 128 to both endpoints on the far side. The list `joins`
specifies edges from x to x+128.

The checker visits all 1,792 coordinate squares and all eight columns.
A four-cycle in a cube must alternate two distinct directions to
return to its starting point without retracing an edge. Thus the square
check covers all four-cycles. The histograms indexed by number of selected
edges are (0,305,41,1446,0) and (3,284,81,1424,0).

A crossing square is full exactly when both its join sites are selected
and the edge between them appears in both facets. The checker verifies
51 or 52 disjoint edges in the common graph. Each forbids one join.
The supplied joins attain the bound for the winning pair. This
certificate does not require a solver, the earlier catalogues, or a
claim that either sample is exhaustive.

## Search replay

Run `python3 -B build.py --search` to recompile with GCC C++20 on Linux
or WSL. It uses the two bundled samples, the coordinate helper in
`../other3/finish.cpp`, and `../../phase84/spectrum/exact.json.gz`.
For each core it enumerates all ways to reach 38 joins on axis 0 while
retaining the supplied sites. It tries every far label, all 128
translations and all permutations among equal ordinary counts. A greedy
matching suffices to discard placements that cannot improve the best
value so far. Otherwise the program augments the matching until it
reaches that threshold or is maximum. A separate Python procedure
constructs an independent set and a matching for the winning placement.
The table records placement trials, with no claim of distinct isometry
classes. This is a native computation outside Lean.

The optional sample check uses the phase-83 `101bank`, its SHA-256
receipt and generator dependencies. For index 1 take the first 96
output records with period 40 from the five-hole/101-ordinary-edge
worker. Index 3 uses all 66 records in the restricted sector described
in `../other3/NOTES.txt`. The sample contents are compared byte by byte.

```sh
python3 -B sample.py /tmp/u83/101bank /tmp/positive87
```

Local measurements were 0.004 CPU seconds for the witness checks, 3.14
for the full sample search including compilation, and 11.67 for sample
regeneration with the existing bank. An early exploratory run of the
period-40 generator was stopped after 47.85 CPU seconds. The final
regenerator stops after the required 96 records. None of these costs
include creation of the earlier bank.
