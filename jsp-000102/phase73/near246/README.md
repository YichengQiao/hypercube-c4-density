# A seven-cube facet with 51 designated and 246 ordinary edges

Let a square-free eight-cube have 88 edges in one direction and 85 in each other direction (profile A). Cut along a light direction. Suppose the near facet has 51 edges in the heavy direction and 246 in the remaining six directions. Then **each of those six directions has at least 37 near edges**. There are 60 sorted near spectra and 146 paired far spectra left by these tests. They are outer bounds. No assertion of realizability in eight dimensions follows.

## Capacities and independent checks on the far facet

The far facet has 37 heavy edges and 264 ordinary edges. Its two ordinary sheets must both have 132 by the six-cube bound. We use the [dense census](../../phase64/census/) including its completeness for 131 and 132. For an ordinary direction with near count $q_i$ the two far counts sum to $85-q_i$.

The 13 holes are the addresses of the absent near heavy edges. A pair of opposite ordinary edges in one slot can both be present only if the slot touches a hole. Hence $q_i\le32+13=45$. By the [five-direction prism capacity](../../phase69/quarter/), the other five columns have at most $\max_k(C(k)+C(13-k))=211$ edges. Hence $q_i\ge35$. Summing the four-prism bounds $36+2k$ on four disjoint cells gives at most 170 edges in any four ordinary directions. Apply these bounds to the complements of all paired six-cube spectra. A signature sorts the six ordered pairs by column and allows simultaneous exchange of the sheets. There are 160 signatures and 64 near spectra.

The far heavy sites must form an independent set of size 37 in the common graph of the far sheets. Equivalently this graph has matching number at most 27 by Kőnig's theorem. [signatures.cpp](signatures.cpp) fixes a representative in the first sheet, orders the sheet spectra, and tests all relevant labelled second sheets from the 3,375,360-element bank. Every isometry used to fix the first sheet acts on both sheets. The second sheet is free to occupy any relative position. A positive test can stop early. For every negative case the [record](sig13000000.json.gz) checks that the number searched equals the full number. There are 151 positive and nine negative signatures.

[screen.py](screen.py) constructs 151 actual 301-edge seven-cubes, checks all 672 squares of each and gives their designated-site words in [screen.json](screen.json). For the negatives it takes unordered representative pairs and directly applies permutations and translations to the second. It checks all 309,760 placements of the nine signatures with a separate matching implementation. Both procedures use the same upstream census. In particular the only spectrum with a 35 is $(35,41,41,43,43,43)$. Its two far sheets each have a 25 in the same column and a 23 in distinct columns. [far35.cpp](far35.cpp) tests just the four possible representatives. For 61,440 placements its counts of matching sizes 28 through 32 are $566,60,26490,763,33561$. None admits 37 sites.

## A useful rigidity property

Let $q\le37$ be the count of any near ordinary column. Discard that axis when forming the common graph $I$ of the two near sheets. The set $M$ of 13 holes covers $I$. Even after deleting any $37-q$ edges of $I$, the remaining graph has matching number 13.

Indeed, if a smaller cover existed, enlarge it to size 12 and use it as the new heavy hole set. Delete one copy of each erased slot. Delete every edge in the discarded column. The result is still square-free, by the cover property and by deletion on each sheet. Its five-column count is at least $246-q-(37-q)=209$, exceeding $\max_k(C(k)+C(12-k))=208$. Kőnig's theorem gives the matching claim. A matching of size 13 must saturate $M$ entirely into its complement. In particular every hole has at least $38-q$ distinct neighbors outside $M$ joined by common slots of other directions.

For general counts one can instead use the [previous twelve-hole exclusion](../../phase72/bulk/). Use all six directions in $I$. Let $T\subseteq M$ be the addresses where the far heavy edge and both light joining edges are present. For each $R\subseteq M$ a necessary inequality is

$$
|N_I(R)\setminus M|\ \ge\ |R\setminus T|+\min(1,|R\cap T|).
$$

In fact this is exactly the obstruction to gaining near heavy edges by changing near heavy sites and deleting the same number of far heavy edges. A cover $K$ of $I$ with gain $g=13-|K|>0$ works if $|T\setminus K|\le g$. Delete the far edges at those sites and any further far heavy edges needed. Only heavy edges were changed. Alternatively enlarge $K$ to size 12 by adding back all but at most one of the lost pins, then delete just one far edge. Such a transfer contradicts the twelve-hole exclusion. Thus fixing all pins, or all pins but any one, forces cover size at least 13. Remove the fixed pins $P$ from the graph. Its minimum cover then has size $13-|P|$, attained by $M\setminus P$. Equivalently there is a matching saturating $M\setminus P$ into the complement of $M$. Hall's criterion for these choices of $P$ is precisely the displayed inequality. [hall.py](hall.py) compares the transfer and Hall tests on all 26,624 three-hole pinned covers of bipartite graphs on two shores of size three. The sharper small-column result and the exclusions below do not need the previous twelve-hole exclusion.

## Excluding a 36

Together with a 36, the other five counts must be $(40,40,42,44,44)$, $(40,42,42,42,44)$ or $(42,42,42,42,42)$. Their sum 210 forces the two hole counts along the 36-column to be 6 and 7. Use the [column projection](../../phase71/column/) with required total 246. Orient the smaller side first. Normalize that side by five-cube isometry, retaining all placements of the other side and all orders of the other quotas. Filter by the costs in every coordinate subset, then by the existence of an integral split of the other five quotas on both sides of each cut. At 131 or 132 edges and 7 to 9 holes the split must occur with the actual hole mask in the dense atlas. No independent rotations of the opposing layers are allowed when testing compatibility.

The 36,000 initial placements yield 45,285 mask and quota rows after subset bounds, 5,880 after integral splits, and 1,210 joint orbits on 661 masks. The old 35-column projection is kept to fix the stable group numbering. [group13.py](group13.py) explicitly verifies the isometry and quota transport for every input. [test13.py](test13.py) adds one necessary condition to the [grouped physical CNF](../../phase71/column/multiple.py). Every hole has a common slot into a nonhole. A fresh literal implies both physical edge variables and at least one witness is required per hole. This is weaker than the rigidity condition above. Solver outcomes in the two passes are 624 negative, 13 positive, 24 undecided, then 21 negative and three positive. All 645 negative answers have C-checked DRAT.

On the 16 surviving masks [words.py](words.py) uses the original physical formulas without the extra literals. The [downset test](../../phase72/p246/README.md) leaves 714 maximal slot-count words. All have total 246, so any covered 246-edge graph must have one of these exact words. The 16 final static refutations also pass C DRAT. The saved actual witnesses occupy 19 ordered charts, with 245 words of sorted spectrum $(36,40,42,42,42,44)$ and 469 of $(36,42,42,42,42,42)$. [stream.py](stream.py) assigns a sheet to each single slot. All nonempty four-slot squares must see single slots of both colors. The assignments are complete modulo simultaneous sheet exchange. No ordinary maximality condition is imposed.

For each of the resulting 5,992 rows, [compare.py](compare.py) reuses the [two pairing engines](../../phase72/bulk/). In each sheet the joining sites must be independent in the common near–far graph. The two matching numbers thus sum to at most 43. Of all labelled pairs of compatible far counts only 233 pass this test, counting repetitions across rows. None passes the far matching bound 27. The additional joint bound in the engines is unnecessary. Both implementations agree on each row and on an overlap control of 32 old rows. The five far signatures with minimum 36 are therefore also impossible. [screen.json](screen.json) lists the remaining sorted near spectra.

## Reproduction and boundaries

From this directory, on x86-64 Linux with BMI2, GCC/G++ (C++20) and Python with python-sat 1.9.dev25, run

~~~sh
python3 -B replay.py
~~~

The replay uses a temporary directory, compares frozen results and recompiles the inherited C proof checker. DRAT is regenerated deterministically. The archived gzip receipts store hashes and lengths for 75,832,174 bytes of negative-mask proofs and 20,802,538 bytes of downset proofs. The [clean CPU replay](cold.txt) of all native steps took 77.51 CPU seconds, 96.32 elapsed seconds and 398,236 KiB of peak process memory.

To reproduce the additional Lean certificate, set `LEAN` to the absolute path to Lean 4.19.0 and run

~~~sh
python3 -B lean.py --lean "$LEAN"
~~~

The [Lean builder](lean.py) uses the physical formulas **without** the additional rigidity clauses for all 661 masks. Thus the 645 negatives and 16 positive downset tests also have an independent proof omitting these clauses. [Facet73_0_661.covered](Facet73_0_661.json) proves for any two physical sheets that are square-free with the designated sites shown in a packet and meet any of its quotas, some input word in that packet dominates their combined slot counts. For an empty word list this is impossible. The builder checks the 1,210 input quotas, records their formulas and proof hashes in [physical0-661.json.gz](physical0-661.json.gz), and uses the [existing physical bridge](../../phase72/p246/lean/README.md). Pass `--export /new/directory` for the full Lean source and LRAT data. The [clean Lean run](cold-lean.txt) generated 86,784,111 DRAT bytes and 130,802,042 compact LRAT bytes. It took 149.234 CPU seconds, 163.88 elapsed seconds and 727,752 KiB peak Lean memory. Its axioms are `propext`, `Classical.choice`, `Lean.ofReduceBool`, and `Quot.sound`. The geometric reductions, atlas completeness, native transport of masks, quotas and trits, coloring census and matching programs remain outside Lean.

Initial mask projection and grouping took 8.67 CPU seconds, the two physical decision batches 23.50, word coverage 7.19, and coloring 2.01. [join1.json](join1.json) records 7.54 CPU seconds for the first CPU join with the binary already compiled. [dual.json](dual.json) records the two local GPU tests with 32 controls, 6.83 CPU seconds, 18.77 elapsed seconds and peak host process memory of 331,668 KiB. CPU replay is the default. For the GPU tests provide the two compiled phase-72 kernels with the recorded hashes to `python3 -B compare.py --ptx /path/to/kernels`. The far signature test took 3.24 CPU seconds with its binary already compiled. The separate negative sweep and all positive checks took 3.66 CPU seconds including compilation. Pilot files with smaller budgets are informational.
