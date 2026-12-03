# Extending the 298-edge shore with weighted score 1366

The last field of source.txt contains 128 bytes in site order for the lower seven-cube $H$. Bits 0 through 6 indicate selected incident edges. Bit 7 indicates membership in the 86-element reference crossing set $T_0$. This is the 1366-score entry of ../both.txt. Both ends agree. There are 190 site edges within $T_0$, of which 94 belong to $H$. Its score is $4\cdot298+2\cdot86+190-2\cdot94=1366$.

## Certified region

An extension keeping exactly $H$, with all opposite edges and crossing sites free, must satisfy the following conditions to reach 683 edges.

* For any profile, the actual crossing set $T$ differs from $T_0$ on at least **10** sites.
* For profile $(88,85^7)$, the minimum required difference is **13** if the crossing column has size 85, and **14** if it has size 88. Every location of the 88-edge column is allowed.

These are necessary bounds. No claim of attainability or of infeasibility for all crossing sets follows. The changed crossing set need not reach any particular weighted score.

Let $x_e$ be the opposite-edge indicators and $y_u$ the crossing indicators. The rows are the vertical-square constraints $x_{uv}+y_u+y_v\le2$ for $uv\in H$, the 672 opposite-square constraints, and $\sum x+\sum y\ge385$. On Boolean variables these rows are equivalent to the unrestricted extension problem. For each specified profile add the eight exact directional quotas after subtracting the counts in $H$. The objective is
$$86+\sum_{u\notin T_0}y_u-\sum_{u\in T_0}y_u.$$
This equals $|T\triangle T_0|$. It has the parity of $|T|$.

Each split in case*.json.gz fixes one actual bit to 0 or 1, covering both cases. At each leaf, multiply the objective by $10^6$ and add nonnegative integer multiples of the rows written as left side minus right side, with the sign chosen so this expression is nonpositive. The resulting affine function is a lower bound on the scaled objective. Its minimum on the full unit box is its constant plus the sum of its negative coefficients. The smallest leaf price in the 50-leaf unrestricted tree exceeds $9\cdot10^6$. The other eight trees have 93 leaves altogether and exceed $11\cdot10^6$ for 85 crossings and $12\cdot10^6$ for 88. Round up using parity. The independent checker reconstructs all signed rows and contradicts the indicated upper bound at each leaf without using any stored minima.

## Constructive trial

star.cpp repeatedly replaces the set of edges at an opposite vertex by a random maximum compatible star, sometimes one edge smaller. Every 128 replacements a bipartite matching yields an optimal crossing set for the current two shores. The obstruction is precisely adjacency in their intersection, so a maximum independent set of that bipartite graph supplies crossings. No square parity or directional constraints were imposed. The seed is 777. A 300-restart pilot took 0.600 CPU seconds. A fresh run of 10,000 restarts, 8,192 replacements each, took 20.325 CPU seconds and did not improve the pilot. The 678-edge graph in paired.edges consists of shores of sizes 298 and 297 and 83 crossings. It changes 39 reference crossing bits. The independently reconstructed matching has 45 edges. Its square histogram in increasing occupancy order is $(0,286,58,1448,0)$. Optimality applies only to the crossings for this particular pair of shores.

## Reproduction

Run in this directory with Python 3.10 or later, without optimization.

    python -B audit.py
    python -B branch.py
    python -B verify.py

The first two programs separately check the nine integer certificates with no solver, in 0.063 and 0.422 local CPU seconds respectively. The first rebuilds the physical constraints and reports hashes in audit.json. The last checks the raw graph and the optimal number of crossings. These are native computations without a Lean certificate.

Optional regeneration with HiGHS 1.16.0 via highspy, and with GCC on x86-64:

    python -B branch.py -1 9 350
    for k in 0 1 2 3 4 5 6; do python -B branch.py $k 11 140; done
    python -B branch.py 7 12 140
    g++ -std=c++20 -O3 -mpopcnt star.cpp -o /tmp/star77
    /tmp/star77 10000 < source.txt > better.txt
    python -B verify.py --write

The runs recorded in trial.txt used 12.969 CPU seconds including intermediate thresholds. Preliminary solver calls also used several CPU seconds. Peak memory was not measured. Regeneration can overwrite certificates. Solver version or platform can affect discovery but is irrelevant to the two integer checks.
