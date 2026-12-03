# Profile A and two ordinary columns of size 40

**Finite exclusion.** No square-free graph of profile A has the facet spectrum below. Equivalently, any two square-free seven-cubes with the stated near and complementary counts in the same coordinate frame have a common-edge matching of size at least 44. A smaller maximum matching would allow 85 independent sites by bipartite duality. Joining the two graphs there would give the excluded eight-cube configuration.

Consider a square-free eight-cube graph with profile $(88,85^7)$. Suppose a facet normal to an ordinary axis has counts $(38,40,40,41,43,44,51)$ in a common frame. The last axis is distinguished. Its opposite facet must then have counts $(47,45,45,44,42,41,37)$. In the [opposite-facet census](../../phase84/spectrum/REVERSE.md) this is index 1, with 128 possible opposite facets. Each label is a complete physical seven-cube in the corresponding quota order. The outgoing joining sites form an independent set of size 85 in the common graph of the two facets, so there are at most 43 omissions.

## Chamber prices

Use the [four chamber bounds](../../phase85/q5/README.md) with the same two cut quotas, 38 and 40. The four uncut ordinary directions now have quotas $(40,41,43,44)$, still summing to 168. The total gap is again two. The prior arguments require only the numerical cut quotas, total ordinary size 246 and distinguished size 51. They imply 2 to 4 holes in each five-cube chamber and 5 to 8 holes in each of the two halves at the 38 cut. Each chamber has gap 0, 1 or 2. Enumerate the chamber placements using the full three banks without any parity restriction.

The labels for these banks and the prism projection table are taken from the phase-85 input. The phase-85 near-link tables for gaps summing to zero or one already cover every required quota pair. For sums of two, use the available entries and compute any missing ones by the same direct relative matching maximization. The program requires a value for every lookup. Outer omission prices depend on the actual far labels and are all regenerated for this spectrum. The minimizations need only be done for canonicalized far chamber/ordered near-quota pairs. The canonicalization handles sheet interchange as well as signed permutations of the four ordinary axes. The first placement test from phase 85 puts both members of each adjacent gap-zero pair in a joint frame. Capped local price searches are conservative.

## Two simultaneous readings

Number the first three directions $a,b,c$ with counts 38,40,40. Reading $2i$ of far label $i$ uses the order $a,b,c$. Reading $2i+1$ exchanges $b,c$ in the entire physical edge set. If the label extends, **both** readings have feasible quota arrays for the same near graph. The two sets of four chambers are indexed by $(a,b)$ and $(a,c)$, respectively. Here the letters in an index denote bit values. Fix the bit $a$. Its two chambers in either reading contain the same directional totals for the remaining three ordinary axes and the distinguished axis. Also, the total number of joins along $b$ in this half is the sum of the two internal counts of $b$ in its $(a,c)$ chambers. This sum cannot exceed the available $b$-link capacity in the first reading. Use the reverse test for $c$.

The common subdivision at fixed $a$ has four four-cube tiles, arranged as two rows and two columns. Each tile has a vector of counts on the four axes other than $a,b,c$. Given the quota of a chamber, enumerate all its possible first-side tile vectors. This uses the actual five-cube banks and all four choices of the splitting axis, all six orders of the other ordinary axes, and both sides. Other translations preserve counts. There are 2,411 distinct quota/first-side pairs. To test a pair of readings, try the first tile vector. The row and column totals determine the other three. Require the resulting splits to be available for all four chambers. This checks only the counts. Extra constraints on the joint tile edge sets are unnecessary for this relaxation.

At each value of $a$ both readings lower-bound the number of omitted outer sites in that same half. Take the larger of the two lower bounds there, and require their sum over the two bit values to be at most 43. For surviving partners tighten each link capacity for the second cut to the **maximum** count supplied by any such partner.

The [audit](audit.py) derives rotations from lower endpoints and splits from physical edge endpoints. It recomputes the grid test with four separate coordinates, beginning in the other row, and checks the two mixed sums of prices. The two unmixed sums already passed the initial filter. Taking the maxima separately is equivalent to testing all four sums. The resulting complete per-reading/per-array lists and link bounds agree byte for byte. The two implementations share the source chamber generator and the upstream scalar prices.

## Grouping different physical labels

Connect labels differing by an exchange of one edge in the stored orientation. These 56 components each have at most four labels. Choose one reading for the whole component, using estimated search work. Any choice gives valid coverage. The arrays are the union over the chosen readings. For each array, take the largest refined link capacity over its surviving labels in the component, separately for each link.

Here the common far chamber need not equal an original one. With a placed near chamber $U$, write $C$ for the matching number of its intersection with the common far chamber and $B$ for the minimum of the original scalar omission prices for this quota. Store the integer
$$R(U)=\max(C,B).$$
For any legal extension with one of the original labels, the actual omission count is at least $C$ by deleting far edges and at least $B$ by its own scalar price. Sum the four actual charged values $R$ and require at most 43. If the sum equals 43 then all four bounds are attained. In a chamber with $R=C$ we may therefore use the compulsory sites of its common matching. Where $R>C$ the program uses an **empty set** of compulsory sites. This convention also applies in the path computation used to bound a gap-two bank. It avoids claiming that the common graph itself has the higher matching number.

The [cached placement search](../../phase86/links/README.md) enumerates all placements within these bounds. At a complete tuple the [rectangle search](../../phase86/batch/README.md) first tries the common far graph, ignoring the extra scalar charges. If needed, it then tries each eligible whole original far graph separately. The comparison fixes a single coherent label across all four chambers and all links. A process interruption or a step cap cannot establish exclusion.

## Counts and cost

There are 9,812 candidate ordered quota arrays after the near link tests. The 256 far readings represent 128 labels in two orders. Independent outer prices leave 1,406,561 reading–array pairs. Joint adjacent gap-zero tests retain 897,268, and the two-reading constraints retain 790,746. The chosen reading in each component leaves 337,935 label–array pairs, or 159,918 component–array pairs. The readings are chosen by an estimate of work, so the chosen count need not be the smallest attainable count.

The 57 successful workers cover all 56 components. The 4,197-array component headed by label 85 was retried in two parts after its bank exceeded the address-space limit. No exclusion depends on the interrupted attempt. **Every array terminated with status zero.** There were 3,483,284,724 steps and 3,896,089 complete chamber tuples. No tuple survived the common-graph test, and no coherent-label retry was needed. The largest array search took 16,971,010 steps. The maximum reported child RSS was 1,865,232 KiB.

The successful workers took 1,033.21 CPU seconds. Including compilation, preparing their inputs and the one allocation retry, the two physical-search invocations took 49.66 and 1,020.80 CPU seconds. Price generation took 100.51 CPU seconds, the first sieve 26.54, coupling 11.47 and choosing readings 2.59. These main stages total approximately 1,212 CPU seconds. The alternative grid audit took another 12.75 CPU seconds. Repeating three component searches with atlas reuse took 26.55 CPU seconds.

## Reproduction

The pure Lean 4.19.0 module [Price87.lean](Price87.lean) proves the conditional pricing argument. A chamber contains a Boolean selection on 32 sites, two matching partitions on those sites, independence for their conflict pairs, and a scalar price bounded by the size of the original-label matching. `Price87.four` proves the loss budget and the compulsory-site conclusion at equality. `Price87.unforced` makes the force set empty when the scalar floor exceeds the common loss. `Price87.twoViews` takes equal counts on the two halves and proves the sum-of-maxima inequality. These statements use only `propext` and `Quot.sound`. The separate arithmetic equivalence `Price87.mixed` also uses `Classical.choice`. The module neither validates the matching program nor checks the full chamber enumeration. Run `python -B lean.py --lean /path/to/lean` to rebuild it with its sole project dependency, `Rect85.lean`, in an empty directory and check the [axiom and source log](lean.json).

Use Linux/WSL, Python 3.11 or later without optimization, and g++ with C++20 on a CPU supporting AVX2. The source and archived data from phases 80, 84, 85 and 86 are required. From this directory run

    python3 -B prep.py
    python3 -B sieve.py
    python3 -B cross.py
    python3 -B audit.py
    python3 -B engine.py
    python3 -B sweep.py
    python3 -B summary.py

The default commands are read-only. The last one alone checks hashes and the complete attribution of recorded decisions without recomputing matching searches. The Python driver constructs the native worker in a fresh temporary directory. Its optional acceleration saves the gap-two bank, freshly generated by that worker, in the same temporary directory so subsequent workers can reuse it. No downloaded binary bank is needed. Repeating the first three groups with the accelerated worker gave identical steps, bank statistics and results. The search records give array ID, number of complete tuples, coherent retries, counted steps and status, as in phase 86. Their source hash identifies the assembled C++ code before preprocessing. The [summary](summary.json) also checks inherited file hashes, normalizing text to LF. The chamber generator, atlas completeness, projections, physical correspondences and native calculations are external computational evidence.
