# The 103+107 split of a thirteen-hole side

Take profile $(88,85^7)$. On a side normal to a light direction $i$, suppose the designated (88-edge) direction contributes 51 edges and the six ordinary directions contribute 247. Suppose ordinary direction $j$ contributes 37 edges there. This report treats the case in which cutting along $j$ gives prisms with 6 and 7 holes of the designated direction and ordinary totals 103 and 107, respectively. The companion split 104+106 requires a separate census.

## Size 129 with a column of 26

The smaller prism has 129 edges, of which 26 are designated. In any ordinary direction the two sheets have 16 common slots. A slot can be selected twice only if at least one designated endpoint is a hole, giving at most 22 ordinary edges per direction. For a cut along any ordinary axis, the four other ordinary totals sum to at most 84. Indeed the two Q4 prisms divide the six holes as $s+(6-s)$ and the capacities at 0 through 6 holes are $32,36,40,42,44,44,46$ by the existing phase63 table. The smallest ordinary column thus has 19 or 20 edges by subtraction and averaging. The designated column is unique.

Cut at a smallest ordinary column. The two five-cubes total 109 or 110 edges. By the size-56 ceiling and orienting the smaller end first, only the following four splits are possible.

| Split | Rooted presentations |
|---|---:|
|53+56|39,791|
|54+55|233,955|
|54+56|134,074|
|55+55|52,909|

The complete [five-cube catalogue](../../phase63/nextfaces/high-five.json) has largest column 12 in size 56, and 13 in size 55. Thus a size-53 root needs a column of at least 14, and a size-54 root needs one of at least 13. Use the normalized minimum cuts of [phase72/min21](../../phase72/min21/README.md) for the smaller sheets, except that size 55 uses the catalogue of isometry classes itself. Generate every labelled opposite sheet. Test the five complementary counts for the minimum-column requirement and a column of 26. Keep every crossing set independent in the common graph of exact size 19 or 20. The bit-parallel early test only rejects if a greedy matching exceeds the **current** complement size.

The 460,729 rooted presentations reduce by six-cube isometries to 65,729 orbits. The unique designated column makes full and marked isometry classification equivalent. The labelled population with the designated axis in a specified position is 504,184,320. `atlas.gz` is an array of eight little-endian 32-bit integers per record. The six direction words are indexed by deleting the axis bit. The seventh entry is the full orbit size before fixing the distinguished axis and the eighth is the number of rooted presentations. `mass.py` checks every physical square and the expected frequency of each class by summing root normalizations over all its eligible cuts, then dividing by the six-cube stabilizer size. For the 55+55 split both roots contribute their own five-cube stabilizer. It also verifies the four totals separately. This cross-check uses the earlier census and canonicalization. It cannot on its own certify that no orbit was missed.

## Gluing the near prisms

The opposite marked prism in the same side has 132 edges and designated count 25. Its four possible classes, each with residual counts $(21,21,21,21,23)$, give 30,720 placements on fixed axes. Keep the low prism fixed and try every high placement. In total this visits $65,729\cdot30,720=2,019,194,880$ pairs. Each remaining ordinary axis has at least $19+21=40$ edges, so $j$ is recoverable as the unique minimum. The low and high prisms are distinguished by the hole counts.

Apply the exact matching and cover enumeration of [phase73/min37](../../phase73/min37/README.md). Four preliminary greedy matchings can only reject pairs with too few possible joins. Among all pairs passing the exact matching test, the independence number is 37 or 38. For 37 the complement of a joining set must take one endpoint of each matched pair. For 38 the complement must additionally take one unmatched vertex or both endpoints of one matched pair. In the latter case the code counts size-38 sets separately, emits **all exact size-37 sets**, and does not require inclusion maximality. Divide by the low-prism stabilizer, acting jointly on the high graph and the crossing set.

| Even ordinary counts | Low classes | Tested placements | Pairs admitting 37 | Exact joining sets | Near classes |
|---|---:|---:|---:|---:|---:|
|1|58,525|1,797,888,000|2,112,002|2,359,843|2,355,389|
|3 or 5|7,204|221,306,880|24,661|31,673|31,673|

The number of even ordinary counts equals the number of odd residual counts in the low prism. All joined rows in the second line have three even counts. The filters in `join.py` allow the opposite-direction totals from the size-131 and size-132 censuses. The placement totals above confirm that this quota test discarded no physical pair. The output format is the [19-field near graph](../../phase73/min37/README.md), with the cutting coordinate $j$ last among the six ordinary axes.

## Promotion

Suppose some ordinary edge outside direction $j$ can be added in the near side. At most one new square across the original cut $i$ can result. Delete its parallel edge in the far side if present, otherwise delete any far edge of the same direction, which exists since the near side contributes fewer than 85 such edges. This preserves square-freeness and the entire profile. The new near side has 248 ordinary edges and still has minimum 37, contrary to [phase73](../../phase73/README.md). An analogous promotion in the designated direction gives the excluded twelve-hole side. No application of designated promotion was needed in these data.

`prune.py` checks all 2,387,062 physical graphs for square-freeness and exact quotas. A second implementation, `bitboard.py`, uses whole-vertex direction masks and XOR shifts to classify all possible single-edge additions. The two streams of survivors agreed byte for byte. The one-even group loses 2,059,809 rows and retains 295,580. The three-even group loses 5,448 and retains 26,225. The separate [direct](../direct/) scan can use the original 31,673 without promotion.

## Fewer boards for the one-even group

Preserve the hole mask and all six quotas under signed relabelling. Within a common mask and quota, group near sheets by taking their edge intersection, keeping at least 237 of the 247 ordinary edges. The smaller board inherits the **original quotas** for computing far requirements. Erasing near ordinary edges cannot invalidate a square-free choice of far edges and crossing sites. Hence a board covering a class is enough for an exclusion. No logical assumption about the greedy grouping is needed.

`bind.cpp` verifies the containment of each original row in the sense that its board is a subgraph up to an isometry. It searches the reverse axis orderings and layer swaps. Since the hole count is odd, the required translation in a given ordering is forced by the XOR of the hole positions on each side. Every source index must occur once. It confirmed 60,315 covering boards for all 295,580 classes. `group10` uses the same format as the near sheets, with the original counts in the last six positions. Row $r$ of `index10` lists the zero-based source rows covered by board $r$.

The [independent count by hole mask](../direct/marked.json) also recovers 504,184,320 labelled size-129 prisms. [Shift74.transfer](../Shift74.lean) formalizes the physical one-edge move.

## Opposite placements on the one-even boards

The opposite ordinary total 263 splits into 131+132. Use the labelled atlas banks from [direct](../direct/) and try both sheet orders. The weak board contributes lower bounds on intersections. For each compatible placement, let $a,b$ be matching numbers in the two ordinary intersections at the cut. The 85 cut edges require $a+b\le43$. The far designated count 37 requires matching number at most 27 in the common far graph. The two-stage thresholds, joint packing inequality and the search over exposed sites are described in [phase73](../../phase73/opposite/alternative/README.md). The implementation uses [alternate.py](../../phase73/odd58/alternate.py) with translated matching retries, together with the greedy and short augmenting-path CUDA lower bounds of [direct/check.cu](../direct/check.cu). All reported counts are native computations. The general matching inequalities and promotion do not replace the need to check the finite searches.

## Reproduction

Use Linux or WSL, Python 3.11+ and g++ with C++20 and BMI2. The source dependencies include phase63/nextfaces and global, phase64/census, phase72/min21 and bulk, phase73/min37, near246, near247 and odd58, and phase74/direct. Run from this directory. The following quick checks use the stored 129 atlas, repeat the physical mass test and greedy matching control, then validate stored far counts.

```sh
python3 -B atlas.py --verify
python3 -B mass.py
python3 -B test.py
python3 -B ledger.py
```

Rebuild the near charts and coverage in a scratch directory with at least 650 MiB free. All the commands check the archived hashes. `join3.txt` is also an input for the separate three-even test.

```sh
w=$(mktemp -d)
python3 -B scan.py "$w"
python3 -B atlas.py "$w"
for k in 3 1; do
  python3 -B join.py "$w" "$k"
  python3 -B prune.py "$w" "$k"
done
python3 -B bitboard.py "$w"
python3 -B group.py "$w"
```

To repeat the alternate GPU placement audit, adapt the device architecture and include path to the local installation.

```sh
python3 -B alternative.py "$w" --kernel
nvcc -std=c++17 -ptx -arch=compute_86 "$w/lower.cu" -o "$w/lower.ptx"
python3 -B alternative.py "$w" --ptx "$w/lower.ptx" --include /usr/local/cuda/include
```

Omitting the PTX selects a CPU-only fallback. This much slower full variant was not timed. Increase the per-batch timeout if necessary.

## Cost and scope

The two rooted generators used 4.786 and 10.300 CPU seconds. Canonicalization used 4.028 and the separate physical mass audit 1.907 CPU seconds. The two near-join scans used 59.255 and 7.700 seconds. Promotion and its separate bit-parallel check took about 15.63 CPU seconds. A sample of 245,760 placements reproduced all 258 resulting classes with the preliminary matching rejection disabled. The two scans and the sample use the same exact matching and independent-set routine. The separate board-containment audit used 2.907 CPU seconds. Small exploratory runs are excluded.

The five quota-group GPU scans used 85.893 host CPU seconds including compilation, 405.493 wall seconds summed over the group calls, and 670,584 KiB maximum child RSS. Of the covering-board placements, 70,107,511 passed the ordinary matching bound and 1,044,850 passed both separate bounds. **None** passed joint packing. In the [three-even run](../direct/far129.json), zero survived even without promotion. These results exclude the entire specified 103+107 case of profile A.

