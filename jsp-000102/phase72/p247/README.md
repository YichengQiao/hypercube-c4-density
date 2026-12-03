# All seven-cubes with 52 designated and 247 ordinary edges

Every such square-free seven-cube splits along its designated coordinate into sheets with **123 and 124 ordinary edges**. There are **15,249 isometry classes**. Exactly **14,904** allow a further ordinary edge, unique in each case. The remaining **345** cannot be extended in any ordinary direction. Every extendible example has a 124-edge sheet with all square occupancies odd. Every nonextendible example has exactly eight even squares on that sheet. The complete set of possible 124-edge sheets has 419 six-cube isometry types.

These are computer-assisted results using the [previous 247 classification](../../phase70/near/) and [its balanced chart decisions](../../phase70/balanced.json.gz). There is no assumption on a second side of an eight-cube. In a profile-A eight-cube the opposite side would have 263 ordinary edges, necessarily split as 131+132 by the unrestricted six-cube ceiling. Within either heavy sheet of the eight-cube, the two sides therefore contribute at least 123+131=254 edges away from the joining axis. By the [50-column exclusion](../c50/) the joining axis has at most 49 edges there. The 85 joins must split into two counts between 36 and 49. Whether any near representative extends to a profile-A eight-cube remains undetermined here.

## Completeness and uniqueness

Twenty feasible charts survive the earlier geometric and Boolean reductions. Each prescribes the 12 missing designated positions and an ordered vector of six ordinary counts summing to 247. In each chart the physical formula requires these counts as lower bounds. In discovery, greedily add ordinary edges to any satisfying graph until none fit. For each maximal ordinary edge set W recorded, append the clause requiring some ordinary edge outside W. The independent C check of the final DRAT proves that every feasible graph is a subset of one of the listed W. Exact quotas are retained in the conclusion. A supplied graph of 247 ordinary edges is used directly, and a graph of 248 contributes exactly those deletions in its single surplus column. The twenty compressed files reconstruct the complete blocked formulas and proofs.

The checker in [atlas.py](atlas.py) generates the 672 coordinate squares directly. It verifies maximality, square-freeness, all column and sheet counts and the odd occupancy property of every 248 representative. For a graph obtained by deleting one ordinary edge, the six even squares are precisely the six through that edge. Two distinct edges share at most one square. Thus the deleted edge and its parent are unique. In particular two deletion graphs are isometric exactly when some isometry carries their marked parents into one another. This also excludes overlaps with the 247-edge maximal graphs.

For each chart, enumerate every signed address permutation preserving both quotas and holes, with either order of the two heavy sheets. Check each complete word orbit against the original maximal lists. A representative parent of 248 contributes one class per orbit of eligible deletions under its own stabilizer. The twenty charts are pairwise inequivalent, verified against all quota-preserving permutations and translations. Since the designated column is uniquely largest, these are also the ordinary cube-isometry classes. There are 3,968 maximal 247 words and 3,840 maximal 248 words in the fixed chart frames. The 163,200 exact fillings in these frames give **1,403,043,840** labelled graphs with the designated axis fixed, multiplying each frame by 92,160 divided by its stabilizer order (including sheet exchange).

| Even squares in the 123 sheet | In the 124 sheet | Across the sheets | Classes |
|---:|---:|---:|---:|
|5|0|1|14,904|
|5|8|1|283|
|9|8|1|14|
|11|8|1|24|
|13|8|3|4|
|15|8|3|8|
|17|8|5|4|
|19|8|5|8|

## Read-only replay

From here in Linux or WSL, using Python 3.10+, GCC and G++20

```sh
python3 -B maxima.py
python3 -B atlas.py
python3 -B sheets.py
```

The external files required are phase70/balanced.json.gz, phase68/next12/labelled.py, phase64/census/canon.cpp and the project proof/q6_recheck/drat-trim.c. No solver is required for these commands. Optional discovery in a scratch copy uses python-sat 1.9.dev25 and `python3 -B maxima.py --record --cpu 120`. All twenty chart-wise downset bounds and the physical sheet-size split are now [checked in Lean](lean/README.md). Completeness of the twenty charts is an inherited input. The two discovery batches used 2.584 and 18.913 CPU seconds through the final C check in each batch. Rebuilding all twenty blocked formulas and rechecking the refutations used 5.31 CPU seconds and 69,628 KiB peak on Linux. The compressed chart proofs and maximal-word lists occupy 10,112,945 bytes.

## Reusing the catalogue

In [atlas.json.gz](atlas.json.gz), `checked` is a list of charts, with keys `id,h,q,automorphisms,reps,size,raw`. Each entry in `reps` gives the hexadecimal maximal word, orbit size within the chart and a list of pairs (edge index to delete, deletion multiplicity). Index −1 means keep the word. The bit indices follow `maxima.bonds` starting at zero. Heavy edges have endpoints x and x+64 and are present at unset bits of the hexadecimal word h.
