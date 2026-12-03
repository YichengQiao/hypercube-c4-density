# Physical contradictions with one and two additions

These lemmas work with an actual graph `r`, two odd shores along axis `k` and the fold of that same graph. They exclude specific forced local configurations. The lemmas themselves take the local configurations as input. To exclude all repairs with the given numbers of edges one needs the separate reductions that derive these inputs from the original graph.

* `Terminal176.impossible` excludes a single missing edge in direction `i` blocked by one selected parallel translate along `j`. The record `Terminal176.Data` specifies the exact crossing statuses, the full vertical square, the complementary transverse arms, the degree constraints and the absence of specified vertical opposite pairs. The lemma derives all hypotheses of `Arm75.impossible_of_counts` from these physical conditions.
* `Terminal276.impossible` excludes the two-site nonparallel configuration. The records `Terminal276.Site` refer to the same graph at `x` and `step x m` with directions `i` and `j` exchanged. Their fields in `Site76.lean` are the complete physical inputs. The proof derives the unique crossing among the four exterior neighbors, then uses degree sums twice. No signed degree identity, satellite arm labels or SAT verdict are supplied as extra hypotheses.

`Field76.field` proves a local signed degree identity from undirectedness and the odd squares incident to the vertex. Within one seven-cube, each selected neighbor contributes its horizontal degree and each unselected neighbor contributes its horizontal co-degree. The sum equals 28. Indeed among two paths through any pair of distinct directions, exactly one preserves the selection bit across its two steps. The seven returning paths all preserve it. `Field76.clique` bounds the degree sum of selected neighbors by charging at least one missing incidence per pair and keeping two specified external directions separate.

Before folding, the two selected exterior neighbors have total horizontal degree at least eleven. They both lack direction `i`. The clique bound then prevents either from lacking `m`. After folding at least one of those two loses `m`, since their counterparts at the second site include at most one crossing. The three selected exterior neighbors in the fold have horizontal degree sum at least seventeen. Charging the lost `m` incidence and the three mutual pairs forces all three to select `i`. The resulting statuses make the required arm sums at the other endpoint of the missing edge impossible. The argument needs no ordering or explicit naming of the four exterior directions.

## Replay

Use Lean 4.19.0, with the compiled phase 75 dependencies (including `Sites75` and `Arm75`) and the output directory on `LEAN_PATH`. In a fresh directory with the four source files run

~~~sh
lean -o Terminal176.olean Terminal176.lean
lean -o Field76.olean Field76.lean
lean -o Site76.olean Site76.lean
lean Terminal276.lean
~~~

Both terminal theorems print the standard axioms `propext`, `Classical.choice` and `Quot.sound`. [terminal1.json](terminal1.json) and [terminal2.json](terminal2.json) record source hashes and sampled compilation costs with their imports already available. [Zero76](README.md) is an independent module for the case without additions.
