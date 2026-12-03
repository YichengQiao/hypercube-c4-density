# One twelve-hole shore with 247 horizontal edges excludes a thirteen-hole shore

Assume a square-free eight-cube with one heavy direction of size 88 and seven ordinary directions of size 85. If a side of ordinary axis $i$ has 12 holes and 247 non-heavy edges, neither side of any other ordinary axis $j$ has 13 holes. This uses the prior small-cube ceilings, the six-cube high-edge census, and the [247-edge chart classification](../balanced.py).

## Four rooms

The 12 holes split six plus six along $j$ by the 247-edge balance theorem. Call the two near rooms $A,B$. The corresponding far rooms $C,D$ have 7 and 21 holes if the $A+C$ side has 13. Write lower-case letters for the totals in the remaining five ordinary directions in these four rooms. Their sum is 425 and their respective [ceilings](../../phase69/quarter/README.md) are 104, 104, 107, 112. In particular $105\le c\le107$. Along the heavy direction split the far side $C+D$ into two six-cube sheets. It has $510-247=263$ horizontal edges. The sheets therefore have 132 and 131 edges, in some order. The spectrum of the near side is obtained by subtracting each of the six far ordinary direction counts from 85.

In a room of size $c=106$ or 107, adding its 25 heavy edges gives a listed high six-cube. Mark each candidate heavy axis. Use the [overlapping sheets enumeration](../deg/README.md) to obtain every possible extension of the two five-cubes of $C$ to the high sheets. If the three known edges in the joining square of a heavy position of $D$ are present, that heavy edge must be absent. On the remaining positions a matching of edges common to both layers of $D$ deducts one additional position per edge. Discard placements with fewer than eleven available heavy edges in $D$. Also demand that the required near counts form one of the admissible 247-edge spectra.

| $c$ | $d$ | Extensions | After heavy positions | After near spectrum |
|---:|---:|---:|---:|---:|
| 106 | 111 | 468 | 452 | 8 |
| 107 | 110 | 1,626 | 444 | 0 |
| 107 | 111 | 192 | 184 | 0 |

For $c=105$, the ceiling sum forces $d=112$. Both $D$ halves have 56 edges. Fix the heavy layer with 132 edges first, and mark the axis and side of its $D$ half. Do the same on the 131-edge layer. Try all relative permutations of the five ordinary coordinates. The first half of $C$ can have 52, 53 or 54 edges, giving 17,436, 26,208 and 1,056 permutation choices respectively after the near spectrum check. For each, try all 32 translations. In all 1,430,400 placements the two halves of $C$ share a matching of at least eight edges. This prevents the required 25 heavy edges there.

## Closing the eight placements

Each remaining far-side room $D$ has exactly eleven permitted positions, so all are forced. The 247-edge near spectrum is $(39,40,41,42,42,43)$ and direction $j$ has 39 edges on this side. The only surviving chart for the near mask and quotas in the [original chart decisions](../balanced.json.gz) has mask 0x124480180122480.

The [new proof](models.json.gz) exhausts the horizontal selections for that chart. For each of its sixteen physical solutions we add a clause excluding exactly its 384 horizontal bits, leaving all auxiliary bits unrestricted. The resulting CNF is unsatisfiable by DRAT. The underlying [original encoder](../../phase68/next12/labelled.py) allows every square-free selection meeting the horizontal lower bounds. Each slot with two heavy endpoints has at most one copy and charges its absence, and all other slots charge each missing copy. The forward threshold network limits lost capacity per axis. Every valid physical selection extends to the true threshold values. The sixteen blocked selections are independently checked with their actual edges, and each attains the exact quotas.

The replay inspects the 672 squares of each of the sixteen near and eight far graphs. Align their ordinary directions by complementary counts, trying both permutations of the equal counts, and try all 128 translations including the heavy-bit reversal. Each side was independently normalized. These alignments cover every possible relative placement. In all $16\cdot8\cdot2\cdot128=32{,}768$ placements the graph of edges common to both sides has a matching of at least 57 edges. Every matching edge requires at least one missing outer crossing. The 128 positions admit at most 71 crossings, short of the required 85. This bound of 71 applies only at this last set of compatible charts.

## Reproduction

~~~sh
python3 -B replay.py
~~~

The Linux/WSL command requires Python 3.10+, GCC and the previous inputs listed in [receipt.json](receipt.json). It recompiles the overlap checker and C DRAT checker in temporary directories, checks the blocked formula and the physical witnesses, and validates the endpoints and disjointness of every matching. No SAT solver is needed. The uncompressed DRAT is 5,879,004 bytes. With the models and metadata the compressed archive is 277,401 bytes. The complete run used 5.046 CPU seconds, 7.619 seconds elapsed and 276,680 KiB peak child RSS. The DRAT, catalogue coverage, preliminary 247-edge classification and placement enumeration are outside Lean. The result here concerns the 247-edge near side only.
