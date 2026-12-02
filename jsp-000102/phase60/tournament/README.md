# Twenty local tables in the regular tournament case

Consider a square-free 683-edge subgraph with direction counts $(85^7,88)$, with the heavy coordinate last. Assume that every geometric heavy-direction edge is contained in at most six *dense* six-faces with two light normals. A six-face is dense when it has at least 129 selected edges. The edge used as a point of incidence may itself be absent. The stage-59 physical dichotomy supplies the unique dense quadrant of each of the 21 unordered pairs and, up to coordinate flips, a regular tournament of the seven light axes. We use the published six-cube bound of 132 as a numerical hypothesis.

## Four six-faces of one pair

Fix a light pair. The four counts sum to $683-85-85=513$. Read the dense corner first, then the corner across its column bit, then across its row bit, then the opposite corner. The table is uniquely
$$
(129+u+v+w,\quad128-u,\quad128-v,\quad128-w),
\qquad u,v,w\ge0,\quad u+v+w\le3 .
$$
Indeed the other three entries are at most 128 and determine their deficits. The sum determines the dense entry, whose ceiling gives the last inequality. There are 20 ordered triples. Every quadrant has at least 125 edges. This describes admissible integer counts for one pair. Simultaneous realization of any prescribed tables on the cube remains a separate condition.

`Tournament60.physicalTables` proves existence directly from the physical edge function, the total count and seven light axis counts, the bound on geometric-heavy-edge incidences, and the six-face ceiling. `Tournament60.twenty`, `Tournament60.codeUnique`, and `Tournament60.cellBounds` give the length and absence of repeated encodings, inverse uniqueness, and the bounds. All four theorems compile with the Lean 4.19.0 kernel.

## Inside one light-normal seven-face

Fix a light axis and its side. After gauge normalization, regularity gives three light normals whose sliced row contains the dense corner and three for which it misses. If the largest dense size is $m$, their row sums are at most $128+m$ and $256$, respectively. The two other six-faces, normal to the heavy axis, each have size at most 132. Every edge of the seven-face lies in six of its fourteen six-faces. Hence
$$
6e\le 3(128+m)+3\cdot256+264.
$$
For $m=129,130,131,132$, the seven-face upper bounds are 300, 301, 301 and 302. If all dense sizes are 129, all three deficits vanish, and the twelve light-normal subfaces have total $3\cdot257+3\cdot256=1539$. A light edge appears five times in that sum and a heavy edge six times. Thus $5e+h=1539$. The opposite light-normal seven-faces together have 598 edges. Each contains 298, 299 or 300 edges, with exactly 49, 44 or 39 heavy-direction edges, respectively.

`Facet60.physicalRows` kernel-checks the two incidence identities for any actual list of retained seven-cube edges, after relabeling its heavy direction as axis 6. `Tournament60.facetUpper` and `Tournament60.at129` check the integer implications from the displayed sums and caps. Application of tournament regularity to count the three marked rows, the coordinate identification of a seven-facet, and the transfer between these two modules are written arguments here. The external six-cube extremal theorem is an input to the physical table theorem. No SAT computation is used.

## Single-facet test

The distributed `representatives.txt.gz` is a byte-identical copy of the stage-52 permutation bank of 8,254 labeled representatives (SHA-256 `50e66f81e90e15a9150c1a493b9849a8f748229985dbff7720741ef417bfda9b`). This bank is a sample of seven-cube graph types. For each representative the seven coordinates are tried in turn as the heavy direction. Permuting or flipping the other six changes neither the test nor the counts. The opposite seven-face is unrestricted. Each check is necessary for using the given representative as a *light-normal facet* in the regular alternative.

Of the 8,254 classes, 8,161 have 296–302 edges. Requiring exactly three light-normal rows containing one dense corner and three with none leaves 2,539 classes (8,986 heavy-axis choices). Requiring each row to be the projection of a twenty-state table leaves 761 classes (1,820 choices). The heavy-normal row additionally has sum at least 246 because the four light-heavy cells total 510 and its opposite two cells have at most 264 edges. In the case $m=129$, none of the 8,254 classes can serve. The 761 count is a necessary-condition upper bound on this finite library. The unrestricted regular alternative and the 683-edge existence question remain open.

`sieve.py` enumerates the twenty tables independently by raw sizes and by deficits. `audit.py` decodes physical edges into seven bitsets, checks mutual endpoint incidence and all 672 coordinate squares of every representative, applies the closed-form admissible-row inequalities, and compares a SHA-256 over every surviving class ID and heavy-axis role. All 761 records before the $m=129$ refinement and the empty list afterwards match.

## Replay

From this directory with Python 3.10+ and Lean 4.19.0 on the executable path, run

```sh
python3 -B replay.py --lean lean
```

The default searches for the seven frozen phase-59 Lean sources under `../../phase59/global`. Pass `--global-dir /path/to/global` to supply those sources elsewhere. The script compiles all nine modules in a temporary directory with one Lean job, compares the source hashes and printed axiom lists with `cold.json`, then runs the two independent physical checks. For the subset that needs only Python, run `python3 -B sieve.py` and `python3 -B audit.py` directly. The local measurements and input SHA are in `cold.json` and `sieve.json`.

