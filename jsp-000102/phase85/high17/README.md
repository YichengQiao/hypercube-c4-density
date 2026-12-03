# At 57 defects and minimum incidence at least eleven

Let $D$ count the even-occupancy coordinate squares of an edge labeling of $Q_8$. Let $v_i$ count the even squares using direction $i$, and $\tau$ be the least number of edge toggles that make every square odd. The following are native computational conclusions.

* If $D=57$ and $\min_i v_i=13$, then $\tau\le15$ for arbitrary binary edge labels.
* If $D=57$, $\min_i v_i\ge11$, and the selected graph is square-free with 683 edges, then $\tau\le15$.

The second conclusion uses the actual graph's edge count and absence of full squares. Neither uses a defect floor or a distance floor on other graphs. We do not assert existence at distance 15.

## Coverage

By incidence parity, each horizontal seven-cube has even defect count, so every $v_i$ is odd. They sum to 114, so the minimum is at most 13. The repair distance is odd. Suppose it is at least 17. Use the [radius construction](../radius/README.md) at threshold 17, with the same minor-shore edge-isoperimetric lower bound. The 170 necessary arithmetic rows retain every minimizing split. As before, if the smaller-layer minimum is 3 and the opposite minimum is 16 at incident count 13, the copied opposite word must itself be shortest. An empty vertical shore covers that case. Four redundant nonempty-shore rows are omitted.

Write $A$ for a shortest lower repair, $B$ for a shortest upper repair and $S$ for the smaller vertical shore. Put $H=B\triangle\partial S$. Crossing squares project to the edge set $A\triangle H$, of size $v$. Thus $|A|+|H|\ge17$ and the required overlap $(|A|+|H|-v)/2$ is at least three at $v=11$ and at least two at $v=13$. The [phase 83 inverse placement](../../phase83/top/README.md) uses two matched anchors at overlap two and three otherwise, and checks the exact overlap afterwards. All split orientations are eligible. The sorted direction-capacity filters use an upper bound obtained by adding horizontal defect incidence and projected edge counts on each axis, ignoring cancellations between the two words. Pairing the largest lower entries with the smallest upper entries tests the easiest permutation. Earlier filters use $|S|$ as an upper bound on the number of shore-boundary edges per axis. Both tests are necessary.

The largest seed bank uses minimum-loss peeling. The collision score is the sum of floors of half the toggle count on each square. Removing a toggle loses one unit on each incident square of positive even toggle count. Total loss over individual toggles is at most twice the score. At least one last toggle attains the minimum loss and hence meets the average-loss test. These restrictions preserve a construction path for every required shortest word. Shortening cuts are used only as witnesses to remove a chart or reduce its size. The exact defect key merges classes only under cube isometry.

There are 66,091 surviving charts and 19,684 defect classes. Each has minimum incidence exactly eleven and a representative with seventeen toggles. There is no chart at thirteen.

## Scoring all realizations

With a fixed defect set, every graph equals the all-odd prefix reference toggled on its representative word and switched by an arbitrary vertex potential. This follows by summing the zero-curl difference along paths, since adjacent steps can be interchanged using square parity and doubled steps deleted. Write $Z,O$ for empty and opposite-only squares and $q(d)=(d-5)(d-6)/2$. The exact wedge identity for a free graph is

$$Z-O-\sum_x q(d_x)=3|E|-2048.$$

The score at 683 is one. The [integer elimination and degree refinement](../../phase82/radius/README.md) implemented with [phase 82 tables](../../phase82/mid/README.md) bounds it for all vertex potentials. Full squares receive penalty $-58$. Negative degree charges are relaxed only upwards. Every recorded search ends without a feasible leaf and strictly below its node limit. No exclusions are taken from a search timeout. The 19,684 decisions use 19 configurations and 108,104,181 refinement nodes.

## Reproduction

Under Linux or WSL with Python 3.10+, GCC C++20 and x86-64 BMI2/POPCNT, keep the phase 82 radius and mid trees, phase 83 top, and phase 85 radius. Run in this folder.

```sh
python3 -B replay.py
python3 -B control.py
```

The first command rebuilds the geometry in a fresh temporary directory and compares the entire ledger and each price record. The optional flags --geometry-only and --prices-only split the two checks. The second command verifies the 1,792 physical squares of a 669-edge graph from the first class. At its attained score of $-41$, the same refinement engine retains a leaf. This control checks retention at a weaker threshold and does not certify that 669 is optimal. The timings are in cold.txt and control.txt. No Lean proof of the enumeration or elimination is supplied.

The function catalogues in coverage.py also supplies seed builders for the separate top calculation. The files roles.py and packed.inc are shared workers for other branches. The two commands above do not use those workers.
