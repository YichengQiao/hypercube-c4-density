# The two even ordinary spectra

Suppose a square-free eight-cube has profile A, with 88 edges in the distinguished direction and 85 in every other direction. In a facet normal to an ordinary direction consider the two spectra in the table. The distinguished column is last. Write \(F\) for the opposite seven-cube and \(r(F)\) for its minimum edge-edit distance to a labelling that is odd on every square.

**Result.** In either case \(F\) has a unique nearest all-odd labelling and \(r(F)\in\{0,2,4,6\}\). At least one of the two six-cube sheets of \(F\) normal to the distinguished column is all-odd. The other is all-odd or becomes all-odd by toggling two parallel edges of one square. These are necessary conditions. Whether either spectrum occurs in an actual profile-A graph remains open in this calculation.

|Index|Near counts|Opposite classes|Excluded here|Remaining at distance 0|2|4|6|
|---|---|---:|---:|---:|---:|---:|---:|
|7|38,40,42,42,42,42,51|63,234|26|32,660|26,693|3,471|384|
|2|38,40,40,42,42,44,51|101,003|31|48,608|47,978|4,171|215|

The last four columns count geometrically possible opposite facets before determining extendability. By the [shore projection bound](../../phase81/Shore81.lean), the lower bound 15 on the global distance to all-odd labellings implies at least \(15-2r(F)\) even squares involving the cut axis. Thus the four columns give lower bounds 15, 11, 7 and 3 respectively.

## Opposite enumeration

The ordinary counts on the opposite are the componentwise complements to 85. They sum to 264, forcing both six-cube sheets to attain the sharp bound 132. There must also be 37 distinguished joins. [opposites.py](opposites.py) reuses the [earlier opposite-sheet algorithm](../../phase84/spectrum/REVERSE.md) and its extremal six-cube atlas. Choose paired quota vectors up to simultaneous permutation and exchange of sheets. The multiset of ordered quota pairs also determines their sums, so on the prescribed ordered total vector it only identifies permutations of equal columns. Normalize the first sheet under the subgroup preserving both vectors, including all translations. Try *all* labelled second sheets with the specified quota. Filter by maximum matching in their common graph. The independent number must be at least 37. All these tests take place in one shared frame.

In [sets.cpp](sets.cpp), quotient the second sheet by the stabilizer of the first within that subgroup. Check that the sum of the resulting orbit sizes equals the input record count. A remaining isometry cannot exchange sheets since the unique 47-total column cannot have equal counts on both. For each common graph list all independent 37-site sets, including nonmaximum ones. Branch on inclusion or exclusion of a site. A maximum matching on the remaining induced graph gives the exact maximum additional cardinality. At equality every exposed vertex of any maximum matching is compulsory, since independent sets use at most one vertex of each matched pair. The code uses the [64-site matcher](../../phase89/facet/column.inc) and retains one representative under the stabilizer of both sheets. The 37-total distinguished axis is unique on the opposite, so this also gives the full cube-isometry classes.

|Index|Quota arms|First-sheet representatives|Raw pairs|Eligible pairs|Pair classes with independent numbers 37,38,39|
|---|---:|---:|---:|---:|---|
|7|5|84|6,912,000|34,349|32,892 / 29 / 32|
|2|6|321|14,874,624|57,818|49,124 / 27 / 60|

The decompressed pairs files contain twelve little-endian unsigned 32-bit words per row, six per sheet. An edge address deletes the axis bit from its lower endpoint. Each text row of the sets files lists the zero-based pair index, first and joint stabilizer orders, independent number, two even-square counts, total number of possible 37-site sets, and the representative sets as 64-bit integers. Bit \(x\) indicates the distinguished join at \(x\).

## Repair and uniqueness

Apart from 3 and 20 exceptional full facets respectively, the sheet even-square counts are \((0,0)\) or \((0,8)\). Enumerating the parity changes from pairs of six-cube edges gives a two-edit correction for every sheet with eight even squares. The two edges are parallel and share a square. The latter follows since each edge belongs to five squares, and their parity change has weight eight.

For the corrected sheets \(A,B\), choose joining bits \(w\) by integrating the edge derivative \(1+A+B\) modulo two from the origin. This is consistent because both sheets are odd on every square. Indeed, sorting a path by commuting coordinate steps and cancelling repeated steps preserves the integrated value. The only other solution is the complement. For the original joining mask \(J\), take the closer solution and let \(d\) be its Hamming distance from \(J\). The resulting full repair has size \(d+b\), with \(b=0\) or 2 sheet edits. This size never exceeds eight for these records.

Any alternative odd sheets are \(A+\partial S,B+\partial T\) for vertex sets \(S,T\), by the same path argument. Take the smaller shore of each cut. The new joining mask is \(w+S+T\) or its complement. The join cost decreases by at most \(|S|+|T|\). For a nonempty shore of size \(s\le31\), the cut size is at least \(s+5\). For \(s=32\) the cut size is at least 32, so that sheet alone would cost at least 30 from the original. The small cut estimate can be checked by the internal-edge recursion in [radius.py](radius.py). Across a split of sizes \(j,s-j\) there are at most \(\min(j,s-j)\) internal crossing edges. Starting with dimension zero and maximizing this upper bound over each split gives \(6s-2E_6(s)\ge s+5\) for \(1\le s\le31\). Thus any nontrivial sheet change increases the sheet cost by more than \(|S|+|T|\), even after subtracting twice the at most two overlapping initial edits. With no sheet change the closer join solution is unique since \(d\le8\).

The physical audit tests the parity of every horizontal and vertical square after repair, checks the original counts and square-freeness, and checks the exact partition of exceptions. It also verifies a product family. Among the distance-two cases, 23,712 and 44,460 respectively are obtained from just 32 and 60 labelled all-odd 303-edge bases by dropping *any* two of the 39 distinguished joins. The distance-six cases have just 52 and 65 distinct labelled nearest bases in the chosen frames. The breakdown by repaired size is in [audit.json](audit.json).

## Exceptions and trust boundary

[rare.py](rare.py) tests every exceptional sheet pair with its joins and every remaining facet with repair size eight. The [index-4 argument and worker](../../phase88/q4/README.md) apply with the ordinary chamber totals changed to \((42,42,42,42)\) or \((40,42,42,44)\). The near cuts still have 38 and 40 edges. Either 40 axis in index 2 suffices. The four chambers have a total of 13 holes and 168 ordinary edges, so their total deficit from the bounds \(36+2h\) is two. The same chamber banks, link bounds and 43-omission test apply. Near placements run in the fixed opposite frame. Connected groups of opposite labels differing by two edge bits are partitioned into groups of at most four. Shared-edge tests relax each group, and any exact retries use coherent original labels. Reaching an array cap leaves the array open until a successful retry.

|Batch|Labels|After scalar price|After tight-neighbor test|Distinct group-array exclusions|
|---|---:|---:|---:|---:|
|Rare sheets 7|3|29,145|15,380|15,380|
|Radius eight 7|23|90,498|41,550|41,550|
|Rare sheets 2|20|37,969|20,636|20,512|
|Radius eight 2|11|19,665|8,582|8,582|

The single initially capped array was 7404 in component 210. The larger-cap retry excluded it in 60,980,255 counted steps. No exceptions remain open. The enumerations and exclusions are native computational claims depending on the cited atlas, earlier chamber reductions and compiled matching/placement code. There is no new Lean certification of this catalogue or these exclusions.

## Replay

Use Linux or WSL, Python 3 without optimization, and the previous phase inputs in their project layout. Full regeneration needs GCC with C++20 and the same x86-64 vector support as phase 88.

    python3 -B replay.py
    python3 -B replay.py --full

The default validates all physical words and short repairs, checks the exception partition, and recomputes the inputs and source hashes of the 51 archived placement batches and all their decisions against the ledger. It trusts the archived completeness, prices and execution records. Full replay also regenerates opposite pairs, join sets, prices, preliminary screens and all placement batches, including the capped attempt. Upstream catalogues remain inherited inputs. The four preliminary price/screen runs took about 143.1 CPU seconds, the placement subprocesses about 88.5 CPU seconds, excluding their assembly and compilation. [summary.json](summary.json) gives the recorded checks and costs. A separate exploratory near-prism census hit its 75-second cap and supplies no premise here.
