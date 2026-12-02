# Twenty-seven direction-compatible square syndromes in the eight-cube

A square-free graph on the actual 1,024 edges of $Q_8$ with at least 683 selected edges and one of the 27 square syndromes below would admit four or fewer physical edges meeting every empty square. This implication, for all direction counts, is the content of the row certificates. Combining it with the [earlier four-edge transversal theorem](../../phase38/four-audit/README.md) excludes every listed syndrome. The transversal theorem is a separately audited native finite proof. In the Lean exclusion it appears under the explicit name `Row353.NoSmallEmptyCover`.

All 27 lie among the 560 rows of the [3,521-row catalogue](../../phase56/ledger/README.md) that passed the [profile A parity test](../../phase56/profile/BATCH.md). The repair of each of these 27 has a single direction with odd edge count. None is the previously handled row 353. Therefore these two arguments together exclude profile A on 2,988 specified entries under the transversal theorem, leaving 533 unexcluded by these two tests. The general existence of a 683-edge square-free graph remains open.

## The finite subcases

Rows are zero-based in the uncompressed [ledger](../../phase56/ledger/remaining.txt.gz), SHA-256 `64245902dd5dba6ec401d49833d9fbfee626b59f5197e1ff3f0369a6105771ea`. Its scope is 53 even squares, minimum directional incidence nine, the horizontal split 16+28, lower and upper repair sizes four and nine, and two vertical positions at distance two. The proof needs only the particular square syndrome once its physical coordinates have been aligned. A signed permutation of coordinates preserves the hypothesis. The template numbers in the table refer to marked graphs built from switches. An isomorphism of marked switch graphs is used only to transfer the integer inequality below. Each physical support and its actual square incidences are verified separately.

| Switch-graph template | Nonempty connected components after removing the two unmarked switches | Roles with $L>3r$, out of 32,768 | New physical rows |
|---|---|---:|---|
| 353 | 7, 3, 3 | 810 | 371, 376, 905, 920, 928, 2058, 2060, 3433 |
| 372 | 7, 3, 3 | 721 | 372, 2061, 2065, 3436 |
| 373 | 6, 3, 4 | 783 | 373, 374, 377, 378, 919, 922, 927, 930, 2059, 2062, 2063, 2064, 2066, 3456, 3457 |

For example, [row 371](Row371.lean) contains sparse edge codes
```text
1 36 68 129 130 131 135 138 139 143 165 166 197 198 655
```
Code $8x+i$ joins lower endpoint $x$ to $x\mathbin{\mathrm{xor}}2^i$. The test for membership in the row's syndrome is a statement about an arbitrary graph $G$ on all cube edges: for every one of the 1,792 coordinate squares $f$, the occupation of $G$ on $f$ is even precisely when $f$ meets this switch set $T$ an odd number of times. An arbitrary permutation of the 28 direction families, sufficient for the older parity test, need not align the physical incidence data used here.

## Proof

Put $H=G\triangle T$, $U=G\cup T$ and $r=|T\setminus G|$. Thus every square of $H$ contains one or three edges. Each of the 27 supports meets 53 squares once, 26 twice, and 1,713 zero times. A switch is marked if some square meets $T$ only in that switch. Thirteen switches are marked. Write $k$ for the number of marked switches absent in $G$. Every empty square of $G$ meets $T$ oddly, so the $k$ missing marked edges meet all empties.

For each twice-touched square join its two switches by an edge of an auxiliary graph. Color the switches by their actual presence in $G$, and let $L$ be the number of auxiliary edges whose endpoints have different colors. A full square in $U$ must contain a switch missing in $G$ because $G$ has no full square. It must also contain a selected switch because any edge missing from $H$ on that square must lie in $T$ and must be present in $G$. Thus there are at most $L$ full squares in $U$.

For any of the three templates and every two-coloring,
$$L+2k\ \le\ 3r+10.$$
The proof fixes the colors of the two unmarked switches. On deleting these two vertices the remaining components have order at most seven. For each component the component cut (including edges to the two fixed switches) minus the number of missing component vertices has a finite explicit maximum. Sum the component bounds and include the possible cut edge between the two unmarked vertices. [Templates.lean](Templates.lean) checks the component maxima in the Lean kernel and derives the uniform inequality. The independent Gray-code calculation verifies every one of the $27\cdot2^{15}=884{,}736$ roles. In all 27 cases the maximum of $L+2k-3r$ is exactly ten.

As $U$ contains $H$, every square meets $U$. The [physical wedge count](../../phase56/ledger/Wedge.lean) gives
$$\#\{f:f\text{ is full in }U\}\ \ge\ 3|U|-2048\ \ge\ 3r+1.$$
Consequently $2k\le9$ and the promised cover consists of at most four actual empty-square-hitting edges. The final contradiction uses the earlier four-edge theorem. This step requires neither the maximum of an all-odd source nor a computer search over possible extremal graphs for these rows.

## Source and replay

* [Generic.lean](Generic.lean) proves the physical implication for any switch predicate, not just a 15-switch list. Its explicit finite certificate hypotheses say no square meets the switches more than twice, every oddly touched square contains a proposed mark, and the corresponding cut bound holds. Each row's Lean file discharges these hypotheses on its actual physical support.
* [Collection.lean](Collection.lean) binds the 27 row IDs and proves the joint exclusion after any verified physical edge permutation taking each face to a face. Its only external theorem hypothesis beyond the graph data is the previous four-edge transversal theorem. `Cover57.Priced.necessary` gives the unconditional four-edge cover of each aligned graph. The catalogue generation and numbering are traced to the byte-checked upstream ledger.
* [generate.py](generate.py) independently reconstructs the template alignments and produces all the displayed Lean source. The diagonal enumeration in [independent.py](independent.py) checks the charge on every marked physical word and builds the [481-edge positive control](independent.json) for row 371. Its occupation counts (zero through four) are $(18,960,35,779,0)$. Adding edge 11 produces two full squares.
* The initial choice of the 27 rows came from previous native search diagnostics. Their proofs require none of those no-survivor assertions. They refer only to the listed supports, finite inequalities and original graph predicates. The 27 implications do not claim an unconditional Lean exclusion at arbitrary direction counts because the native transversal argument has not been fully formalized.

Run with Python 3.10+ and Lean 4.19.0. All compiler outputs go in a fresh temporary directory. On the original Windows workspace, omitting `--lean` uses the installed project toolchain.
```sh
python -B independent.py
python -B replay.py --first --lean /path/to/lean
python -B replay.py --jobs 2 --lean /path/to/lean --receipt my.json
```
The first Lean command verifies the generic proof, all three marked-graph bounds and the physical theorem for row 371. The second verifies all 27 physical supports and their joint theorem. The Python comparison and formal build read the phase-56 ledger, profile audit and five inherited Lean modules only. The earlier transversal proof has its own audit and controls, and was last replayed for [the phase-56 row-353 proof](../../phase56/ledger/cold.json).

The [cold receipt](cold.json) records all 35 modules, 173.842 wall seconds, 256.034 summed compiler CPU seconds and 2,929,152,000 bytes for the largest single Lean process. Each row took about 6.5 seconds. The certificate reports standard Lean axioms only.

The separate [hypergraph cold run](hyper-cold.json) includes the general four-switch-face criterion and row 371. Its nine modules took 100.744 wall seconds and 99.811 summed compiler CPU seconds, peaking at 2,929,180,672 bytes for one Lean process.

For a support that can meet a square three or four times, [Hypergraph.lean](Hypergraph.lean) supplies an additional general reduction. A square full in the union requires at least one missing switch and an odd number of selected switches on it. An empty target square has odd switch count and no selected switch. The physical wedge count forces the number of candidate full union squares to exceed three times the missing switches. A cover of at most four for all candidate empty squares on every such role therefore suffices. The kernel theorem `from_sublists` reduces the roles to the sublists of the explicit switch list. A list of fifteen distinct edges has exactly 32,768 such choices. Run `python -B replay.py --first --hyper` to verify this universal extension as well as row 371. It supplies a checking criterion for other supports without claiming exclusions there.

