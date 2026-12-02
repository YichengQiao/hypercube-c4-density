# All-role physical SAT checks on the A-compatible catalogue

Every row names a set $T$ of fifteen actual cube edges. Its defect set $D$ consists of the 53 squares meeting $T$ an odd number of times. An aligned target $G$ has even occupancy precisely on $D$. A refutation here applies to every alignment of that physical signature and every assignment of the fifteen switches. The word *A-compatible* describes how the test cases were selected: a role, a direction-count profile or a previously proved four-edge transversal bound is never a clause of the mother formula.

**All 532 formulae have a certified status.** For 183 listed physical orbits, any square-free $G$ with at least 683 edges is impossible. Every refutation passed an independent DRAT check. The other 349 formulae have explicit local satisfying assignments, each retaining 66–90 raw edges when the remaining bits are zero. No search reached its conflict limit. Combining the 183 exclusions with the 27 previous transversal exclusions and the independently verified row 401 leaves exactly these 349 of the original 560 A-compatible rows open by these particular arguments. The preceding four-edge transversal proof remains a dependency for its own 27 rows. The restricted catalogue does not cover the whole $Q_8$ question. [Complete manifest](full-manifest.json) · [Proof archive](certificates.zip) · [Disjointness and exact row lists](intersections.json)

## From a physical target to clauses

For an edge set $X$, let $Z(X)$ and $F(X)$ count its empty and full squares; $O(X)$ counts squares consisting of exactly two opposite edges. Put

$$
Q(X)=\sum_{v\in Q_8}\frac{(d_X(v)-5)(d_X(v)-6)}2.
$$

Count adjacent selected pairs at vertices and on faces. The vertex count is $\sum_v\binom{d_X(v)}2$. On a square with $j$ chosen edges its contribution is $j-1$, corrected by $+1$ when empty, $-1$ for two opposite edges, and $+1$ when full. Each selected edge lies in seven faces. Substitution, with $|V|=256$ and 1,792 faces, gives

$$Q(X)+O(X)+3|X|-2048=Z(X)+F(X).$$

Every summand of $Q$ is nonnegative at integer degrees. Suppose $G$ is square-free and has at least 683 edges. Set $H=G\mathbin{\triangle} T$, $U=G\cup T$ and $r=|T\setminus G|$. Every square has odd occupancy in $H$, so $U$ has no empty square. The identity gives

$$Z(G)\ge 1+Q(G)+O(G),\qquad F(U)\ge 1+3r+Q(U)+O(U).$$

All target empty or opposite-edge squares belong to $D$. Away from the squares touching $T$, the two graphs have identical odd occupations. Every full face of $U$ contains both a switch missing from $G$ (because $G$ is square-free) and a switch present in $G$ (because $H$ has odd occupancy and therefore omits an edge of the full face). These are distinct edges. Consequently the formula need only count possible full faces meeting $T$ at least twice. It evaluates the opposite and empty terms on their complete candidate sets. For $Q$ it only includes endpoints of $T$, a lower bound on each nonnegative degree cost. It imposes the required parity on every touched face and explicitly forbids fullness on $D$. Dropping remote constraints can only enlarge the set of models.

One raw DIMACS variable per represented physical edge holds its occupancy in $G$. The auxiliary conjunction and threshold variables have deterministic extensions. Weighted prefix variables can be set to their true threshold values for any input satisfying the cap. Thus any genuine target in this chart extends to a satisfying assignment. The parameters for [the generator](../spins/physical.py) are `make(index, None, spins=False, roots_mode='endpoints')`. In particular the deletion count $r$ is determined by $G$ inside the formula, so one refutation treats all $2^{15}$ switch roles. A certificate applies after any signed-coordinate relabeling because that relabeling preserves occupancies, degrees and edge counts. These are native SAT certificates with a paper semantic reduction. The independent Lean theorems for [row 401](../physical/Chart401.lean) and [the 27 cover rows](../cover/README.md) keep their own verification scope.

## The immutable pilot

The [original 32 cases](cases.json) occupy the first 32 entries of the full batch in increasing zero-based catalogue order. Their SHA-256 is `de578b01b6f5eabd104123ff2e8b47301f493c1a151c1a0fa843a3be7c7e0f7c`. The 13 independently verified refutations are for rows $0,1,2,3,12,14,16,23,50,151,152,156,161$. The other 19 formulae have stored local assignments. Putting their unrecorded raw edges at zero produces only 73–84 selected edges. A second program rebuilt all 1,792 faces from opposite vertices, evaluated both physical budgets and independently rejected a false proof consisting solely of the empty clause for row 0. [Pilot cold replay](cold.json) · [Physical positive and negative controls](controls.json)

## Replay

The cold checks run with Python 3 and GCC on Linux or WSL; a SAT solver is unnecessary. Run from this directory:

```sh
python3 -B sweep.py --receipt my-cold.json
python3 -B intersections.py
python3 -B controls.py
```

For the pilot alone use `python3 -B run.py`. The large sweep uses the same source as the pilot and an independent C checker built from the [project's pinned drat-trim](../../../proof/q6_recheck/drat-trim.c). The compressed verification archive contains one distinct certificate per UNSAT row, the exact case manifest, and the original pilot data and receipt. The full manifest supplies every input CNF digest, variable and clause counts, solver status, actual conflict count and per-proof digest. For each SAT case it supplies the raw physical edges set to one. The cold run regenerates CNFs, verifies every DRAT, extends every stored assignment through all auxiliary gates, checks every clause, and independently recalculates the two physical budgets for every such assignment.

The Linux discovery command, `python3 -B sweep.py --discover`, requires `python-sat` with Glucose4. It expects no pre-existing full release and preserves the pinned pilot. Discovery is serial, with 20,000 requested conflicts per row; an unfinished search would be marked UNKNOWN. The SHA-256 of the uncompressed [3,521-row source ledger](../../phase56/ledger/remaining.txt.gz) is `64245902dd5dba6ec401d49833d9fbfee626b59f5197e1ff3f0369a6105771ea`. The input parity sieve is checked against the [560-row list](../../phase56/profile/batch-input.json). The [intersection audit](intersections.py) repeats signed-coordinate normalization on those 560 rows and verifies each image by rebuilding the odd-incidence squares after moving all switch endpoints.

For a standalone replay, extract [certificates.zip](certificates.zip) into an empty directory and run `python3 -B verify.py` there. The archive contains the formula generator, indexed input, C checker with its original license, a method note and complete proof or satisfying-assignment evidence. It occupies 31,832,073 bytes. Its SHA-256 is `f02c32b4f02b0c752fb480ca389f19ed8d9ea18e93e602b8a5ae2411bdcf5bfc`. The 183 uncompressed proof traces contain 126,517,248 bytes. The 32 pilot records are included byte-for-byte and are the first 32 records of the combined manifest.

The 532 stored solves used 93.774 CPU seconds in aggregate, with 70–8,234 actual conflicts per row. The complete discovery pass, which reused the pinned pilot and independently checked every certificate, used 141.450 CPU seconds and 154.649 wall seconds. Its peak process size was 66,272 KiB. A fresh workspace replay recomputing all CNF hashes, the 183 C proofs and the 349 physical assignment costs took 52.647 CPU seconds and 65.152 wall seconds, with the same peak. The orbit audit regenerated all 560 complete canonical signatures in under half a CPU second. [Discovery costs by batch](sweep-discovery.json) · [Cold receipt](sweep-cold.json) · [Standalone replay receipt](standalone-cold.json)
