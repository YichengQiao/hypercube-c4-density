# High defect counts on a six-edit shore

Suppose a square-free eight-cube graph has at least 683 edges, 59 even squares, shortest all-odd repair length 17 and least directional defect count five. If a shortest repair avoids an axis attaining five and has six edits on one shore of that axis, **that shore has 18, 20, 22 or 24 even squares**. This conclusion holds for every direction profile.

The two horizontal words have sizes 6 and 11. Their symmetric difference has five edges, so the six-edge word is a subset of the larger word. By copying, each shore needs at least six edits. Hence the six-edge word is shortest on that shore and has maximum degree three. Both shore defect counts are at least 18 by the [phase 81 small-word census](../../phase81/five/README.md). They sum to 54 and are even.

For every remaining six-edge weight $a=26,28,\ldots,36$, [top.py](top.py) takes every eleven-edge seed of cancellation $33-(54-a)/2$ from the [phase 81 seed generator](../../phase81/axis/) and tries all six-edge subsets. Test the minimum directional count and explicit strict shortenings. This calculation allows zero loss. The six seed counts in order are 253, 22, 4, 1, 0 and 0. Only the first two groups have surviving charts, respectively 22,144 and 416. Comparing complete lists of transformed defective squares leaves 22,126 classes. The two [phase 91 spin tests](../../phase91/tri17/README.md) retain 495 and zero. All of these decisions and the catalogue are native computations.

## Replay

Use the [phase 92 runtime requirements](../five17/README.md) and run from this directory.

~~~sh
python3 -B replay.py check
python3 -B replay.py all
~~~

The first command checks the stored outcomes. The second rebuilds the catalogue, recomputes the 1,792-square incidences on every representative, repeats all successful plans in [results.gz](results.gz) and compares scalar controls. The first run recorded 7.30 CPU seconds for setup and geometry and 45.68 seconds for pricing. [cold.json](cold.json) records the separate clean replay.

## Directional parity sample

The five non-common edits account for all odd edit counts by direction. On a fully odd graph every direction has the same parity of edge count, by summing the 64 square parities for each axis pair. An input graph with exactly one even column would thus require one or seven odd edit counts. Seven is impossible here. The proportions with one odd count among the sampled positive-loss repair lists were 26,004 of 123,905 at length 15 and 148,407 of 636,421 at length 17. These are stratified samples of within-row signatures. The groups have different sampling rates and can overlap. The proportions describe the sampled lists only.

To reproduce [profiles.json](profiles.json) use an empty scratch directory.

~~~sh
python3 -B ../flat17/positive.py /tmp/positive92
python3 -B profiles.py /tmp/positive92
~~~
