# Three crossings at distance fifteen with no vertical edit

Assume D=57, distance 15, minimum crossing count 3 and a shortest repair with no vertical edit on this minimizing axis. The one-edit case is covered [separately](../arms/README.md). By Rows82.flat the two horizontal words share six edges. Their lengths are 6+9 or 7+8. Pick the shorter shore A, of size n. If it is not shortest for its syndrome, replace A by a shortest word and copy the same symmetric difference to B. This preserves all square parities. The new total length is at most twice the new length of A plus three. Since it must reach 15, the only possible shortening is from 7 to 6, giving a new shortest pair 6+9. Thus we may require A shortest, with degree at most three. A single-site switch in eight dimensions bounds both degrees by four.

There are 54 shore defects. The counts differ by at most 18 since only three edges differ. Both counts are even. For each n and a=18,20,...,36 defects on A, generate A if a≤20 (n=6) or a≤24 (n=7), otherwise B. Use the previous [small](../../phase81/five/README.md) or [upper](../../phase81/axis/README.md) generator and explicitly check exact parity weight. A common isometry normalizes the seed and transports the other shore. Try every six-element subset of the seed and all required edges of the other shore outside it, with no connectivity test. Each remaining edit can change the defect count by at most six.

## Shared tests with unit

The adaptation of gauge.cpp rejects only witnessed strict shortenings, dropping the tied-switch test of phase 81. It forms a signature from the entire list of 57 defect squares in a permuted and reflected frame. Hashes choose the frame only. Equal lists imply isometric syndromes. For any size-15 word with the same syndrome as the graph's defect pattern, flipping the word makes every square odd, and the assumed distance makes it a shortest word. We may therefore use a single representative regardless of whether the original edit sets are isometric. The density tests use no direction profile.

We reuse the [15-edit roles and source-field bounds](../../phase80/connected/README.md), with the explicit defect count changed from 53 to 57. The deletion, transversal, distance and empty-square conditions there remain universal for a hypothetical 683-edge graph. Every role left after depth 24 is retried at depth 40 for three and 60 for unit. The script requires every deep tail empty. Traces reproducibly hash the exact ordered input, role and output blocks. They are external computational evidence.

The 4,111,231 root-table entries reduce to 3,116,837 terminal words. All 197,256,992 roles close, including 51 retried. Geometry took 72.08 CPU seconds and density 1,882.39 CPU seconds. The independent diagonal-based checker verifies physical syndrome, split, hashes and isometry coverage of all rows through the final quotient. It finds 2,969,568 distinct orbits for three. It does not prove that the upstream seed census is complete. The audit for three used 159.12 CPU seconds.

```sh
python3 -B geo.py /tmp/three85
python3 -B solve.py /tmp/three85 --two
python3 -B ../audit85.py /tmp/three85 three
```
