# Horizontal repairs with three removals

The original graph $G$ is any square-free subgraph of $Q_8$ with at least 683 edges. Fix any cutting axis. Let $K$ agree on all crossings and have odd horizontal squares on both shores. A removal belongs to $G\setminus K$ and an addition to $K\setminus G$. No restriction on the original degree or direction profile is imposed.

* `Five77.fourAdditions` proves that three removals imply at most four additions.
* `Five77.positive` proves in the same setting that at least one of the two quantities $Q(K)$ and $W$ is positive. Here $Q(K)=\sum_v(d_K(v)-5)(d_K(v)-6)/2$ and the waste $W$ counts removals with both endpoint crossings selected plus additions without both crossings selected.
* `Pivot77.spent` bounds the number of incident edits at a vertex by its horizontal degree in $K$.
* [Four additions](FOUR.md) strengthens the bound to **at most three additions** by a mathematical argument with a short finite enumeration. This stronger proof lies outside the Lean modules listed here.

The setting of the first two theorems uses actual edge indicators and vertex addresses in the inherited `Core75` model. In the Lean signatures the second graph argument `r` denotes $K$, not the removal count. `Repair75.delta r g` counts removals. [The earlier note](../../phase76/next/README.md) explains the geometric proof for the first two theorems. The first theorem uses the sector charges and two-payer geometry. The second also uses `Sharp76.threeDeletions` to rule out improving the removal count by toggling a horizontal vertex star. No assumed unrestricted upper bound is needed.

## Rebuild

Use Lean 4.19.0 and rebuild the phase 76 dependencies first. From a working copy of this directory, with the directory containing the prior compiled modules on `LEAN_PATH`, run

~~~sh
export LEAN_PATH=".:$LEAN_PATH"
for m in Payers77 Flat77 Five77 Pivot77 Positive77; do
    lean -o "$m.olean" "$m.lean" || exit 1
done
python3 -B third.py
~~~

Use a semicolon as Lean's path separator on Windows. [The Lean receipt](five.json) records the source hashes and single-module measurements with phase 76 dependencies precompiled. The five local invocations took 8.125 CPU seconds and 5.938 elapsed seconds in total. The largest sampled peak working set was 395,866,112 bytes. Both public graph theorems report only `propext`, `Classical.choice`, `Quot.sound`. The Python check uses the standard library and compares deterministic fields to [third.json](third.json) when present. It took 0.03125 CPU seconds in the saved run. For each pattern the receipt lists the third blocker weight of the second removal, two bits denoting a translated payment, whether the third removal is $TT$, the number of placements before the field filters, and the surviving list. All lists are empty. Counts before these filters total 41 for $TT$ and 16 for $TU$.

[Stitching repairs](GLUE.md) proves that, for a 683-edge square-free graph, at most one axis can admit a repair with three removals. It gives two routes, one using the phase 35 distance lower bound and another using the phase 46 even-square lower bound. Neither needs the finite check in `third.py`. [Spread](SPREAD.md) gives a horizontal even-square bound. Both notes separate the kernel-checked arithmetic from their geometric and prior computational inputs. After the commands above, run

~~~sh
lean -o Spread77.olean Spread77.lean
lean -o Glue77.olean Glue77.lean
~~~

[Pairwise edit bounds](PAIR.md) extend the stitching method to arbitrary repair sizes and give lower bounds 15, 16 or 17 according to the direction parities. Run `lean PairEdit77.lean` separately. The copies of prior reports in `../prior` document results used as inputs. Their large historical verification archives are separate from this distribution.

The results leave open the 683-edge question.
