# Three light directions with twelve-hole sides

Assume a square-free eight-cube with one heavy column of size 88 and seven light columns of size 85. Suppose three light directions each have a side containing exactly twelve of the forty missing heavy positions. This note gives a covering list of **109 integer tables** for that case, before the subsequent physical searches. A surviving table is only a necessary condition. This computation uses native enumeration and the earlier finite results cited below. It supplies no Lean proof of the enumeration or of catalogue completeness.

## Cells and joining counts

Flip the selected axes independently so these sides have bit 1. Their three pair intersections have sizes 4 or 5 by the [two-side bound](../quadrants/README.md). Write these sizes as \(u,v,w\) on pairs 01,02,12 and the triple intersection as \(t\). All six orders of the pairs come from permuting the axes, so take \(u\le v\le w\). In binary order with axis zero least significant the eight cell hole counts are

\[
 k=(4+u+v+w-t,\ 12-u-v+t,\ 12-u-w+t,\ u-t,\ 12-v-w+t,\ v-t,\ w-t,\ t).
\]

The free directions in a cell are the heavy one and four more light ones. Write \(e_x\) for the count in those four light directions. Their sum over cells is 340. Each of the 32 base edges of a four-cube can occur in both heavy sheets only when a heavy edge at one of its endpoints is absent. A hole touches four base edges. Also, each sheet has at most 24 edges, and the whole cell has at most 56, with every column even at equality. Thus

\[
 e_x \le D(k_x) = \min(32+4k_x,40+k_x-(k_x\bmod 2),48).
\]

The tests \(0\le k_x\le16\) and \(\sum D(k_x)\ge340\) leave nine types. Allocate the deficit \(\sum D(k_x)-340\) among the eight cells in every possible way.

For selected bit \(b=1,2,4\), let \(c_{b,x}\) be the number of joins to \(y=x+b\), where the bit of \(x\) is zero. Each of the three join lists sums to 85. Write \(q=k_x+k_y,\ s=e_x+e_y+c_{b,x}\). The necessary bounds are \(c_{b,x}\le\min(32,16+q)\) by the same endpoint test, and \(s\le C(q)\) by the [six-cube capacity](../quarter/README.md). The only possible \(q\) values are 4, 5, 7, 8, 20, 21 with respective bounds 100, 101, 107, 108, 112, 112. If \(s=112\) both five-cube sheets attain 56, so the join count and all four other light column sums are even.

If \(q=7,8\) and \(s+32-q\ge131\), the **entire** prism has 131 or 132 edges. Enumerate every possible heavy axis, every distinct join axis and both orders of the two cells in the [131/132 atlas](../../phase64/census/). Test the ordered tuple of two hole counts, two within-cell sums and join count. Decreasing the maximum join count while the indicated tuple is absent only removes individually impossible values. Each assigned lower value receives the same test. Omitting this test if the prism has at most 130 edges or another hole count can only enlarge the list.

## Opposite sides and parity

Each positive side has 246 to 248 light edges by the [previous shore bounds](../../phase68/next12/README.md) and the complementary upper bound \(132+132\). The [74 classes](../near248/README.md) at 248 split the twelve holes six–six on every light axis. The other two chosen directions require a four–eight or five–seven split. Thus only 246 and 247 are possible. A chosen light column of this side has at most \(32+12=44\) edges and at least the light total minus 208, by \(100+108=101+107=208\). For a four–eight split at 246, 38 is ruled out by the [matching result](../matching/README.md).

The negative side has 264 or 263 light edges since the six whole light columns sum to 510. Its two heavy sheets must therefore have counts 132+132 or 132+131. Project every atlas representative onto two ordered, signed axes. Record four within-cell sums followed by two joining counts on each marked axis. Unmarked coordinate changes cannot affect these counts. The eight-vector of the negative side must be a sum of two such records. The two banks contain 4,024 and 540 records at 131 and 132. The primary test also compares common five-cube counts in one sheet across the three negative sides. The independent computation omits this extra test and obtains exactly the same 420 tables.

Represent the parities of the four cell columns as a four-bit word. Each single count is at most \(\min(16,8+k_x)\). Each pair sums to at most 24 by the eight disjoint coordinate squares in the two sheets. Enumerate possible parity weights and allow all placements of the odd bits. At cell sizes 55 and 56 also require a weight seen in the [five-cube table](../../phase63/nextfaces/high-five.json), considering every possible heavy axis. A saturated join with \(s=112\) requires equal words. For the 131/132 prisms tested above, require the weights of both words and their XOR to occur jointly in the actual atlas projection. The XOR of all eight words must be 15 since each light column totals 85. Finite backtracking leaves 123 tables.

## Marked 247-edge sides

In the [247 frontier](../middle/) there are 95, 3,470 and zero remaining records at minimum column 39, 40 and 41 respectively. Thus scanning the first two groups covers all 3,565 records. Mark both other selected axes in either order. On each axis the positive side is uniquely the one of size 4 or 5, if it exists. Preserve the order of the remaining four coordinates when splitting the actual 64-bit hole word into four 16-bit words. This gives 74 count signatures and 8,775 distinct records including the actual masks and remaining column quotas.

Each cell sum is bounded by the exact [four-cube prism price](../../phase63/transfer/caps.txt) of its word. Between adjacent cells with hole words \(H,K\), the joining count is at most \(16+|H\cup K|\), since every site outside the union allows at most one join. Translations and permutations on the remaining coordinates preserve these bounds. Each 247 side must admit a marked record meeting all eight inequalities. Here the signature test leaves 238 tables and the eight inequalities leave the same 238. Their intersection with the parity list contains 109. There are 36 of type \((4,4,5,2)\), 37 of type \((4,5,5,2)\) and 36 of type \((5,5,5,3)\). The only tables with all three near totals 246 have IDs 114, 256 and 384.

## Reproduction

From this directory use Linux or WSL with Python 3.10+ and a C++20 compiler. The default commands check the frozen results. The optional flag --record writes new receipts.

    python3 -B trial.py
    python3 -B parity.py
    python3 -B near247.py
    python3 -B geometry247.py
    python3 -B audit_base.py
    python3 -B audit_marked.py

The first two receipts report 0.730 and 0.141 CPU seconds. The two audits report 1.122 and 0.295 CPU seconds. Times include C++ compilation where applicable and exclude interpreter start-up. The marked audit also recomputes the primary domain for direct comparison. The costs are per recorded call.

The uncompressed base.json.gz is compact JSON with SHA-256 c8656d3b833e8328a571bb68e625c5aaba4a9f30fa5cf23f36bf20e1f568811e. A zero-based index addresses a row containing the quadruple, eight hole counts, eight within-cell sums and three lists of four joins in increasing zero-bit address order. The parity_and_physical field of geometry247.json lists the 109 IDs.

The first audit reads individual lower endpoints, builds its own projections of both six-cube atlases, and distributes the deficit \(\sum C(q)-425\) on each cut before deriving the join counts. It uses forward checking for parity and compares every retained table and ID. The second audit deletes the two marked bits in descending order, checks the entire marked domain including every ordered mask against the primary domain, and compares every table projection and both resulting lists of IDs. It also verifies the balanced splits at 248. Both audits share the upstream catalogues and mathematical capacity bounds.
