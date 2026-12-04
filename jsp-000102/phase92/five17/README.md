# A horizontal shortest repair on every minimum-five axis

Suppose a square-free eight-cube graph has at least 683 edges, exactly 59 even squares and distance 17 from the fully odd edge labellings. Suppose the smallest number of even squares using any one axis is five. **For each axis attaining five, some shortest repair avoids that axis.** This result excludes positive minimum vertical counts. A horizontal repair remains possible under this test. There is no assumption on the eight directional edge counts.

## Reduction

Fix one minimizing axis as vertical. Choose a shortest repair minimizing its vertical count $z$ and suppose $z>0$. Project the vertical edits to a set $S$ of sites in the seven-cube. Let $R$ be its edge boundary and $t$ its number of internal edges. Write $A,B$ for the two horizontal edit sets, of sizes $n,m$. Their crossing defect pattern is $A\triangle B\triangle R$.

If either side could be repaired with at most six edits, the [copying construction](../../phase81/Shore81.lean) would give a repair of length at most $2\cdot6+5=17$ with no vertical edits. Therefore $n,m\ge7$ and $z=17-n-m\le3$. Every seven-edge side is shortest within that seven-cube and has maximum degree three. Full-cube shortestness bounds degrees on the other sides by four. Each site of $S$ has degree at most two on each side, since flipping its eight-edge star would otherwise shorten the word or tie and reduce $z$.

Write $b=|B\cap R|$ and $k=|A\setminus(B\triangle R)|$. With $|R|+2t=7z$ the three-set parity count gives
$$k+6+3z=n+t+b.$$
Both sides have at most $2z$ hits on $R$, and triangle-freeness gives $t+1\le z$. Using both orders of the identity yields $t=z-1$, $k\le3-z$, and $n+d_B(x)\ge9$ at each site $x\in S$. Thus a two-site set is a link and a three-site set a two-edge path. **Arms92.pack** proves this arithmetic for Boolean subsets of any common slot list under the stated cardinality assumptions.

## Exhaustion

The two horizontal defect counts are even and sum to 54. For each split [pilot.py](pilot.py) adapts the [phase 87 placements](../../phase87/arms/) to 17 toggles and 59 defective squares. Fix one side using the [phase 81 peeling rule](../../phase81/axis/), then select $n-k$ edges from $B\triangle R$ and $k$ from its complement. Check all eight crossing counts and the copying bound on each axis. A cut that strictly shortens the repair or ties and reduces the vertical count rejects the placement. First compare lists of actual transformed squares within rows. Then [classify.py](classify.py) reconstructs all physical incidence counts and applies the full isometry key across rows. A new class is attributed to its first group in the displayed order.

| Vertical | Horizontal sizes | Direction tests passed | After cuts | After within-row grouping | New classes |
|---:|---:|---:|---:|---:|---:|
|3|7+7|306|306|92|83|
|2|7+8|22,500|4,644|2,024|1,661|
|1|8+8|721,052|177,899|66,728|66,290|
|1|7+9|208,433|127,136|75,101|53,607|

[audit.py](audit.py) uses separate radial and tangential choices, a separate square incidence table, and direct cut changes computed from the selected vertices. It regenerates 952,291 directional passes. Of these, 373,472 map to one of the retained 121,641 defect classes, and all 578,819 others have a shortening or a vertical-count improvement. This method checks for inclusion before checking cuts, explaining the difference from the column headed “After cuts”. It shares the seed generator and final isometry key.

The [phase 91 spin bound](../../phase91/tri17/README.md) excludes 116,021, 5,340, 262 and 12 classes in the four successful plans. [scores.json](scores.json) records the parameters, digest, timings and 460,896,567 nodes in successful searches. The records in [scores.gz](scores.gz) use the phase 91 format. The six remaining words each have at most three edits outside axis 3. **ArmsData92.valid** checks this on the actual words in Lean. **ArmsData92.terminals** then gives the 682 bound for any free graph with any of these six patterns, using **Words91.bound**. The lists and their correspondence to the catalogue are checked by [export.py](export.py) and [replay.py](replay.py). The geometric exhaustion, its correspondence to the Lean data and the 121,635 spin decisions are native computations.

## Replay and cost

Keep the earlier sources under phases 80–87 and 91. Run from this directory in Linux or WSL with Python 3.10+, assertions enabled, GCC C++20, AVX2, BMI2 and POPCNT. Leave CUBE48_EMIT_PLAN unset.

~~~sh
python3 -B export.py
python3 -B replay.py check
python3 -B replay.py cold
~~~

The first two commands verify stored data. The last starts with an empty temporary directory, runs both geometry implementations and tests 124 successful decisions using the wider scalar worker, including all 12 final-plan decisions. Initial geometry took 16.05 CPU seconds, the independent placement audit 18.10, and pricing shards 240.25, including unsuccessful attempts. These measurements exclude separate setup and Lean compilation. The [cold replay](cold.json) took 33.66 CPU seconds for both geometry runs and 9.66 for the scalar checks. Full recalculation of every successful native decision is available separately.

~~~sh
python3 -B replay.py all
~~~

With the compiled upstream modules Arms83 and Words91 on LEAN_PATH, run Lean 4.19.0.

~~~sh
lean Arms92.lean
lean ArmsData92.lean
~~~

The printed axioms of both main theorems are propext, Classical.choice and Quot.sound. No four-edit bound is used.
