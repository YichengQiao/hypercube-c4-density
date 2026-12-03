# Stitching two physical repairs

Use the graph and address convention of `Core75`. The distance `Shared78.distance g h` counts edited physical edges in either direction. `Shared78.Repair3 g r i` means agreement on all crossings along axis $i$, odd horizontal squares on both shores of $r$, and three edges of $g$ absent from $r$. The label `PairBase78.minority g i j` counts the less frequent parity among the six directional edge counts of $g$ outside the pair $i,j$.

## Physical construction

`Shared78.discrepancy` integrates the difference on the common directions to a vertex potential. It adds one direction at a time. On the zero half it keeps the existing potential. On the other half it copies the potential across that direction and adjusts it by the edge bit. Flat square parity preserves every direction already treated. `Shared78.shores` proves that the new graph `Shared78.stitch` has both prescribed sets of odd squares. `Shared78.uniform` proves uniform parity on the remaining direction pair by transferring across each coordinate step, then descending to address zero. `Shared78.cost` bounds total edits by adding the two repair costs, deducting all common-direction edits of the replaced repair, and adding at most the number of vertices labelled one. `Shared78.outCost` separately bounds removals.

## Results and hypotheses

* `Shared78.glued` and `Shared78.uniqueAxis` use the three explicit inputs `Shrink`, `NoEven` and `FullLimit`. [Unique78](../Unique78.lean) supplies them, giving a full-odd graph at distance at most 12 whenever three-removal repairs along two distinct axes exist. Axis uniqueness uses the additional hypothesis that every all-odd graph is at distance at least 13.
* `PairBase78.necessary` proves the minority bound on actual common-direction edits. Indeed every pair of other directions has an even sum of column sizes in a repaired shore pair. This follows by grouping the four occurrences of each odd square.
* `PairBase78.paired`, `PairBase78.pair`, `PairBase78.equality` and `PairBase78.light` use `ShrinkN n` and `NoEvenN n`. [Twin78](../Twin78.lean) supplies them at $n=26$. Given a full-odd distance lower bound $\tau$, the sum of the two distances is at least $\min(27,\tau+\min(2,\mathrm{minority}))$. In fact stitching saves at least the larger number of common-direction edits, truncated at two, whenever the sum is at most 26. The statements allow arbitrary crossing choices in each repair, and the distance then counts any crossing edits as well.

The numerical applications of the earlier distance floors 13 and 15 are for an exactly 683-edge square-free graph. Those distance results remain earlier computer-assisted inputs. See the archived [phase 35](../../phase77/prior/35.md) and [phase 39](../../phase77/prior/39.md) texts. Their underlying certificates are outside the present replays. The unrestricted existence question remains open.

## Module replay

Use Lean 4.19.0 with the phase 77 imports on `LEAN_PATH`. In a scratch directory containing these ten source files run

~~~sh
export LEAN_PATH=".:$LEAN_PATH"
for m in Shared78 Integrate78 Uniform78 Stitch78 Loss78 Distance78 PairBase78 Parity78 Pair78 Profile78; do
    lean -o "$m.olean" "$m.lean" || exit 1
done
~~~

Use a semicolon instead of a colon in `LEAN_PATH` on Windows. This only compiles the local modules. The complete phase 78 runner additionally checks the geometric inputs and the resulting public theorems. [Stitching receipts](glue.json) and [pair receipts](pair.json) give the ten source hashes, printed axiom reports and per-module measurements with imports precompiled, totalling 12.141 CPU seconds and 11.255 elapsed seconds. The largest sampled peak working set was 319,283,200 bytes.
