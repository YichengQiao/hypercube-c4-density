# Rank inequality for downsets of the seven-coordinate cube

`MonoRank61.bound` is stated for an arbitrary Boolean function on `Fin 128`. Containment is bitwise subset, and rank is the Hamming weight on seven bits. Assume the true vertices form a downset, contain every vertex of rank at most two, and have cardinality m between 40 and 43 inclusive. For the integer rank price with values 21, 15, 6, −3, −9, −9, 0, 21 in increasing order of rank, the sum over the true vertices is at least **426 − 6m**.

Add six to the charge of each true vertex. The 29 low-rank vertices then contribute 426. A true vertex of rank at least five, together with its subsets and the compulsory low-rank vertices, would require at least 45 vertices. The remaining ranks are three and four, whose shifted charges are +3 and −3. The file gives an explicit perfect matching of the 35 rank-four vertices to distinct rank-three subsets. Each true rank-four vertex forces its partner true. The matching contributes a nonnegative total.

The finite counts, subset tests and matching identities are kernel reductions in Lean 4.19.0 with `import Std`. The replay checks the SHA-256 of the source, compiles a fresh copy in an empty temporary directory and checks the printed axioms of both public theorems. In this directory run

```sh
python3 -B rank_replay.py --lean /path/to/lean
```

`MonoRank61.no_high` uses `propext` and `Quot.sound`. `MonoRank61.bound` additionally uses `Classical.choice`. The recorded run took 5.281 CPU seconds and 5.315 elapsed seconds, with 622,952 KiB peak working set. The statement is a conditional bound on a downset. Applying it to a cube-graph cut requires the graph-to-downset reduction separately.
