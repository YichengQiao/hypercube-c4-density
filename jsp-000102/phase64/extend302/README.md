# Extending the 20 regular-tournament 302-edge layers

Fix one of the 20 seven-cubes in `../census/facet302.json`. Its direction sizes are (42,42,42,46,46,46,38). A 296-edge opposite layer with sizes (43,43,43,39,39,39,50) makes the required 598 horizontal edges. Among the finite opposite layers constructed here the best result is **677**. For arbitrary square-free opposite layers with those direction counts we prove an upper bound of **91 connecting edges**, improved to **89** for roots 5 and 6 and to **90** for roots 7, 8 and 10 (IDs begin with zero). These bounds leave the desired 85 connectors open. No translation period is imposed.

## Physical opposite layers

The 14,147 physical entries representing the 11,244-class stage 56/57 pool include no graph whose sorted column counts dominate the target, even before demanding the target edge count. We therefore generated new seven-cubes. Each mother is the prefix parity edge function, toggled by the XOR of a Boolean spin at its two endpoints. Every square has odd occupancy. An anisotropic vertex-switch search of 25,000 seeded starts produced 13 labelled 297-edge mothers, each with (43,43,43,39,39,39,51). Every one of the 663 one-heavy-edge deletions is a distinct square-free 296-edge labelled graph. All are outside the previous pool up to cube isometry by their directional spectrum. On the 20 roots, 3!·3!·128 alignments per partner give 61,102,080 directly checked placements and minimum matching 51, hence 77 connectors and 675 edges. See `pairs.json`, `joined.edges` and `partner296.edges`.

Around each mother we tested all 11,017,633 choices of up to four vertices to switch, independently of the later relative isometry. Sorting the direction counts tests if a switched mother can be trimmed to the target. The 143,229,229 trials yield 316 distinct labelled dominating parents. Of these, 313 have the original sorted spectrum and three have an additional two edges in a 39-edge role. We permit every choice of deletions to the final spectrum. The 29,122,560 parent placements represent **13,033,543,680** labelled parent/placement/deletion choices. Overlaps between different parents are allowed. In root order the exact smallest common matching sizes are

```text
51 51 49 49 51 53 57 53 56 51 53 51 53 51 51 53 56 57 57 56
```

If r deletions remain and a current matching has size m, the matching after them is at least m−r. For further improvement below m, a completion must delete an edge of that particular matching. `complete.cpp` branches over all its edges in directions with unspent deletion budget. Once m is below the incumbent, filling out the unused budget arbitrarily supplies a legal lower witness, and the search continues wherever an even smaller matching remains possible. All 20 winning edge sets are reconstructed from stored words. The separate labelled-path matcher finds a matching and a complementary independent crossing set of the claimed sizes. `best.edges` has 677 edges, 79 connectors, directions (85,85,85,85,85,85,88,79) and square histogram (0,315,7,1470,0). For this search family forcing 85 connectors creates at least six squares since 43 omitted sites cannot meet all edges of a 49-edge matching.

## Unrestricted local upper bounds and their fractional limitation

For each fixed layer we used all 280 coordinate four-cubes (35 choices of normals, eight cells each). Across the 20 roots there are 1,340 distinct raw masks and 55 isometry types of fixed four-dimensional lower layer l. Given a square-free upper layer U on a cell, the permitted connectors are independent in l∩U. Its unrestricted optimal score with unit edge weights is |U|+16−ν(l∩U). Adding an edge to U cannot reduce this quantity, so it suffices to maximize over maximal square-free U. We generated all 140,088 labelled maximal graphs by branching on an unhit coordinate square: omit one of its as yet undecided edges, retaining the preceding choices. Every omitted edge needs a square in which it is the sole current omission. This necessary condition can only get worse upon further omissions. At a terminal it gives precisely maximality. Summing exact prices over each parallel family yields an excess over the desired total of at least 6, with an exact minimum of 10 for roots 0 and 9 and 6 for all others. The respective best slab bounds are 274 and 270 on axes 0,1,2,6, where the four horizontal target counts sum to 179.

For horizontal weight a and crossing weight b, both positive, choose any maximal square-free graph P containing U. For a chosen crossing set C we may retain all P except the edges of l∩P induced by C. Thus the optimal cell score at this P is

```text
a |P| + 16b − min_M { b |M| + a e((l∩P)[V \ M]) } .
```

The displayed minimum is a bipartite minimum cut with source/left and right/sink capacities b and physical edge capacities a. For a≥b its value is b times the matching number. For a<b the program tries a feasible greedy flow as a lower bound and, if needed, all 256 choices on the left. For each residual right vertex the minimum contribution is min(b, a times its remaining degree). A truncated computation is used only when it cannot improve the current cell price.

We evaluate the seven (a,b) pairs (2,1),(3,2),(4,3),(3,3),(3,4),(2,3),(1,2). All cells use the same 448 opposite-edge and 128 connector variables. We add exact horizontal counts, Boolean boxes and the standard coordinate-cube ceilings through dimension seven on the opposite and vertical faces. In particular, the imported ceilings for Q5,Q6,Q7 are 56,132,304. The fixed-root classification is a separate result of the stage-64 census. [Zhou, seven-cube preprint](https://arxiv.org/abs/2611.27284v2)

Three nonnegative integer dual price lists on these 5,628 inequalities, with denominator 2²⁰, give universal connector bounds. Multiply each inequality by its stated nonnegative coefficient, add the seven signed equality prices, and bound each positive residual coefficient with its unit box. This gives the numerators 95,699,499 (root 0), 93,497,469 (root 5) and 95,807,924 (root 9). The same certificates can be transported by role-preserving isometries and checked against each different actual lower root. Taking the best of these and the unit-weight slab bound gives the integer statements above. The floating solver only found coefficients. `dual.py` and `price_transfer.py` verify the selected bounds with integers.

For every one of the 20 roots the outer relaxation itself contains a **fractional solution with all 296 horizontal and 85 crossing marginals**. `coherent.json` gives explicit integer numerators over 10⁶. Their minimum slack on the 5,628 inequalities is at least 68,702/10⁶. We also tested the seven weighted exact cell bounds on every coordinate Q1,Q2,Q3, using direct crossing-subset enumeration. For roots 17 and 19 we average the numerator vector over the six automorphisms preserving the actual fixed graph and its direction roles. This preserves all previously checked inequalities and gives denominator 6·10⁶. All 20 assignments pass the extra tests. The seven price ratios and these ceilings therefore cannot rule out 85 through any linear combination, regardless of the number of shared labelled edge variables. Other weights or different constraints, as well as integrality, remain possible. The fractional vectors are separate from the physical 677-edge graph.

## Reproduce

Run these commands in this directory using Python 3.10+ on Linux/WSL and G++20. The neighbouring `../layers` provides the common matching and physical audit code.

```sh
python3 -B closure.py
python3 -B pairs.py
python3 -B closure.py --full
python3 -B cells.py
python3 -B coherent.py
python3 -B small.py
python3 -B dual.py
python3 -B price_transfer.py
```

The default price replays use the standard library and recompile a small C++ lookup generator. Run `python3 -B pool.py` to check the historical pool using the six public inputs in `pool.json`. The 188 parents needed for the 360 edits are reconstructed from published switch recipes and the Minamoto graph. Three intermediate and final physical hashes are recorded in `../layers/README.md`. The empty-directory public replay for all three studies is `python3 -B ../layers/portable.py --full`. To regenerate the seed search use `g++ -std=c++20 -O3 -march=native spins.cpp -o /tmp/cube64-spins && /tmp/cube64-spins 25000 160 | cmp - mothers.txt`. The 13 recorded mothers alone suffice for the complete finite proof. Price rediscovery via `--record` additionally uses NumPy/SciPy from the project's environment.

The seed search cost 8.35 CPU seconds. The direct 663-partner check used 3.309 CPU seconds, and the larger parent enumeration and matching proof including compilation took 3.601 CPU seconds. The unit local price scan used 0.817 CPU seconds. Discovery of all 20 rational primal points and their checks took 94.188 CPU seconds and 106.678 wall seconds. Discovery of the three exact dual lists took 14.522 CPU seconds; checking all transfers during discovery took 2.515. The largest recorded peak is 168,524 KiB. Individual receipts report wall-clock times and memory.
