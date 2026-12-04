# No zero-loss edit on a flat minimum-five repair

Let a square-free eight-cube graph have at least 683 edges, 59 even squares and shortest all-odd repair length 17. Assume the smallest number of even squares using any axis is five. In **every** shortest repair avoiding **any** minimizing axis, each edit meets at least one square of odd occupancy in the input. Equivalently every edited slot has positive loss. This result and the [positive vertical-count exclusion](../five17/) leave the positive-loss flat words to be tested. The proof here uses native computations.

## Removing an edit

Suppose an edited edge $e$ meets seven even squares. Toggle it in the graph. The resulting graph is still square-free because each affected square originally contained zero or two edges. It has at least 682 edges and 52 even squares. Its distance to the all-odd labellings is exactly 16. Indeed the remaining word attains 16 and any improvement would give a shorter original repair. The distinguished axis has four crossing defects, and at most one axis has fewer than four. Only the direction of $e$ lost seven defects. All others lost one.

The new graph still admits a length-16 horizontal repair. Choose one minimizing the size $n$ of its smaller shore word. Copying across four defects shows that each shore needs at least six edits. If either needs exactly six, copying gives a horizontal word with $n=6$. Consequently for $n=6,7$ the smaller shore word is shortest on that shore, so has maximum degree three. At $n=8$ allow four, the full-cube bound, on both sides. The two slot lists differ on four slots so share six. The two horizontal defect counts sum to 48 and are even. Both are at least 18 by the [phase 81 shore census](../../phase81/five/README.md), since the shore minima lie between 6 and 10. For equal lengths label the receiving side with the larger weight.

## Two score calculations

[prefix.py](prefix.py) fixes the larger shore using the phase 81 seed bank, then extends every six-edge overlap to the required smaller size. It checks the directional test, removes explicit strict shortenings and groups by transformed lists of physical squares. [zero.py](zero.py) reconstructs the incidence counts for all 3,044 charts. [classes.py](classes.py) gives 1,930 distinct isometry classes.

Use the [phase 91 spin test](../../phase91/tri17/README.md). For the graph after toggling, the necessary score is at least $3\cdot682-2048=-2$. Add three to the integer maximum *after* elimination, then use the original threshold of one for the gap search. The full-square penalty remains 60. The numbers remaining after each plan are 1,196, 173, 93 and 30.

In [lift.py](lift.py), try all 1,024 physical slots on each remaining representative, including vertical slots. Discard only slots in the representative word (which would cancel and shorten the target repair), slots incident to an existing defect and restorations with minimum other than five. Allowing all axes is essential because isometry grouping can rotate the distinguished axis. This gives 22,573 candidate restorations and 13,026 exact isometry classes. At the original threshold of one the two plans leave 337 and zero. The proof uses neither a global upper bound of 683 nor a bound on the roles of the hidden edit.

## Reproduction

Requirements are as in [five17](../five17/README.md). Run from this directory.

~~~sh
python3 -B replay.py check
python3 -B replay.py all
~~~

The first command checks stored indices and outcomes only. The second regenerates the full prefix and restoration catalogues, compares the formula inputs and every successful calculation in [decisions.gz](decisions.gz), then runs 43 prefix and 22 restoration scalar controls. [cold.json](cold.json) records this full replay in 118.64 process-plus-child CPU seconds. Passing plans used 554,230,342 and 8,986,051 search nodes respectively. No theorem here verifies the native decision worker or its coverage in Lean.

## Separate feasibility samples

The following optional measurements are independent of the proof. Use an empty scratch directory. Select evenly spaced seeds from the listed banks, then evenly spaced representatives from each sample for the price tests.

~~~sh
python3 -B sample92.py /tmp/sample92
python3 -B positive.py /tmp/sample92
python3 -B rates.py /tmp/sample92
~~~

[sample.json](sample.json) permits zero loss. [positive.json](positive.json) enforces positive loss on all exterior slots. For $j$ remaining exterior slots the horizontal weight can increase by at most $5j$. Each such slot requires a horizontal square of even final edit multiplicity, and on such a square $h$ new incident edits increase cancellation by at least $h/2$. [rates.json](rates.json) records a first pass with width 19 and a node limit of 48,000. The pass retains 532 of 3,350 sampled classes. These samples do not decide the positive-loss branch.
