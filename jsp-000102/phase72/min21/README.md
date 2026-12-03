# The 130-edge six-cubes with minimum column size 21 in the mixed split

In profile A a near seven-cube with 52 heavy edges and 248 ordinary edges leaves 262 ordinary edges on its far side. Suppose these split as 132+130 on the two heavy sheets. Subtract the known sorted near quotas and all ordered spectra of 132-edge six-cubes from the six 85-edge quotas as in ../mixed/roots.py. For minimum 21 the only possible 130-edge spectra and the exact counts of their six-cube isometry classes are

| Sorted spectrum | Classes |
|---|---:|
|21,21,21,21,21,25 |2,727|
|21,21,21,21,23,23 |58,183|
|21,21,22,22,22,22 |167,982|

There are **228,892 classes** and 10,482,568,704 labelled graphs. This catalogue alone does not decide extendibility. Other minima are outside its scope.

## Coverage

Normalize a 21-edge column as the cutting coordinate. Its two five-cubes sum to 109, so their sizes in ascending order are either 53+56 or 54+55 by the bound 56. Use [the earlier census](../../phase64/census/six.cpp) with the indicated thresholds changed, and all developed upper sheets of the corresponding size in [the high five-cube table](../../phase63/nextfaces/high-five.json). Completeness of this table and the three-, four- and five-cube bounds 9, 24 and 56 are inputs.

The lower five-cube has 53 or 54 edges. On a minimum column it has at most 10 joins. The sheets sum to at least 43 or 44. The smaller has at least 19 or 20, respectively, and the larger at least 22. Normalize the smaller four-cube by signed permutations. A four-cube with at least 19 edges split on a minimum column has at least 15 edges in its two three-cubes together. Thus its smaller three-cube has at least 6 and the larger at least 8. The inherited lift enumerates both levels from all square-free three-cubes, allowing every labelled placement of the larger sheet and every independent set of joins in the common graph. Parallel normalizations are common isometries of the whole graph. At each split, the other sheet is free to occupy any labelled position.

After testing the six-cube spectrum, fast.h excludes only common graphs with twelve distinct disjoint edges, found in increasing or decreasing direction order. The selected 21 joins must be independent, leaving only 11 omitted sites. The full matching and independent-set enumerator then produces every remaining set of 21 joins. The canonicalizer from phase64/census/canon.cpp checks all squares and chooses an invariant vertex flag, then a canonical word among all compatible signed orderings. It also counts ties for the stabilizer order.

| Split | Anchored lower sheets | Compatible sheet pairs | Pairs admitting joins | Anchored six-cubes | Classes |
|---|---:|---:|---:|---:|---:|
|53+56|3,996,540|2,490,842,304|264,660|499,576|104,054|
|54+55|103,483|14,676,046,784|1,089,531|2,437,553|219,137|

Exactly 94,299 classes occur in both scans. The 9,755 classes occurring only in 53+56 must be included.

## Independent physical multiplicities

mass.cpp and verify.py check every sector of every canonical graph. Count its 21-edge signed columns leading to a smaller five-cube S of the chosen size. In S, sum over minimum columns and signs placing the smaller four-cube T first, allowing both signs in a tie. For each such choice exactly |Aut(T)| orderings give T its canonical label. The sum of these counts over both cuts divided by the order of the six-cube stabilizer is therefore the number of anchored six-cubes in the original split enumeration. The program enumerates all 384 four-cube isometries on physical edges, counts both split multiplicities independently and reconstructs both original canonical streams byte for byte. It also checks all 240 coordinate squares for each final graph. These checks use the reported six-cube stabilizers. They are native computations, with no Lean proof claimed.

## Replay

Use a Linux or WSL environment with Python 3.10+ and G++ supporting C++20. From this directory:

```sh
python3 -B atlas.py
python3 -B mass.py
python3 -B build.py --output /tmp/v21.gz
python3 -B verify.py /tmp/v21.gz
```

The first two commands rebuild and audit the 53+56 catalogue, also retained as atlas.gz. The third rebuilds 54+55, merges both catalogues and verifies the sealed digest in build.json. The last checks the physical multiplicities in the merged table. An existing merged file suffices for the last command. Each packed row is eight little-endian unsigned 32-bit words. The first six represent directions in order, the slot index being the endpoint with the direction bit deleted. Last are orbit size and the combined anchored multiplicity. Uncompressed SHA-256 is `1a45b2b20675756a7c61f0afc19f58cc582b61b0f880be729b45c0043d67372d`.

The primary measurements in CPU seconds are 27.792 + 5.279 for the first scan and canonicalization, 136.993 + 22.877 for the second scan and combined canonicalization, and 4.109 + 6.804 for the two mass checks. These exclude pilots and an additional full cold replay of the first split (35.741 CPU seconds). Peak recorded RSS for individual generation and canonicalization processes was 373,960 KiB. No GPU or SAT solver is needed for the catalogue itself.

