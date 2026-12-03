# Seven crossing defects with no vertical edit

Assume a square-free graph of size 683 with 53 even squares. Take a minimizing direction with seven crossing defects. Suppose a closest fully odd repair uses no edits in this direction. The two horizontal edit sets then have total size 15 and symmetric difference of size 7. Their intersection has **four** edges. No such graph occurs in this computation.

## Geometry

By the copying bound (Shore81.floor) each face needs at least four edits on its own. The two horizontal sizes therefore lie between four and eleven. The horizontal defect counts are even and sum to 46. The [small-face radius test](../five/README.md) gives minimum 16, so up to interchanging faces the smaller count is 16, 18, 20 or 22. Each edit can affect at most six horizontal squares. These tests give the 29 rows of geo.rows. A row key records the larger word length and that word's horizontal defect count. The other two values are uniquely determined. The horizontal restrictions of the chosen global word need not be minimum repairs of their own layers.

The [layer generator](../axis/upper.cpp) enumerates words of size $m$ and horizontal defect count $a$ by growing to cancellation $3m-a/2$. No single or adjacent double star can shorten a globally minimum word. The layer degree cap is four. The [growth argument](../axis/README.md) explains the lower thresholds and the quotient by isometries.

* If the other word has size at most five, select the four common edges. A possible fifth edge outside their set must share a horizontal square with at least one of the four. Its vertical square has only one edit, so without such a neighbour it would violate the earlier positive-loss result. [Source](../five/light.cpp).
* Otherwise, enumerate both banks. Root the smaller bank by permuting all seven axes and orienting either endpoint of any selected edge to zero, so its edge becomes address zero. For each pair $e<f$ in the other word, use a fixed translation and coordinate swap taking this root to $e$. The second common edge must map to $f$. Require that the first two common addresses are exactly $e,f$. This visits every allowed relative placement, since it is the composition of the fixed move with one rooted isometry. [Source](../five/last.cpp).

Test positive loss for the word and all new edges after a tied star switch. Check the least directional count and the copying bound on other low-count axes. Canonical keys come from actual cube isometries. The [ledger](geo.json) pins all geometry streams. It counts 552,231 rows with multiplicity. Removing identical word strings leaves 485,576. There is no further syndrome deduplication.

## Physical exclusion and independent checks

The phase-80 role and field tests (see [here](../../phase80/connected/README.md)) checked **82,094,723 masks** in 450,701,450 nodes at depth 24. Two roles needed depth 48 and were rejected in 165 and 375 further nodes. [All 98 blocks](field.json) have recorded input, mask and depth-24 output hashes. [Separate SAT proofs](../seven/README.md) for both tails were checked with drat-trim. This is not a Lean certificate for all rows.

From this directory on Linux with Python 3.11+ and C++20 g++ use

~~~sh
t=$(mktemp -d)
python3 -B geo.py "$t"
python3 -B audit.py "$t"
python3 -B solve.py "$t" --two
python3 -B ../seven/spins.py --flat --scratch "$t"
~~~

The independent diagonal checker confirms the square counts, a witnessing split in each row, and linkage to every terminal block. Fresh regeneration of the entire geometry passed that check. The initial geometry needed 21.104 CPU seconds. The main terminal test used 1,154.570 CPU seconds and 574.013 wall seconds with two workers. The maximum parent or individual child RSS was 153,836 KiB. The whole terminal test ran once. Removing --two selects one worker.
