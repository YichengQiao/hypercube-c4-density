# Two holes in each chamber cut out by columns 38 and 40

The [extended calculation](TIGHT.md) also rules out five or six holes in any chamber, leaving only two multisets.

Suppose a square-free eight-cube graph has profile $(88,85^7)$. On one side of an ordinary cut suppose the designated count is 51 and the ordinary sum is 246. Cutting this facet further along any two ordinary columns of sizes 38 and 40 leaves four chambers. **Each must omit at least two of its 16 potential designated edges.** This is a computer-assisted restriction. No spectrum with 38 and 40 is eliminated altogether here.

## Reduction to one exceptional pattern

With $h$ holes, the preceding [chamber argument](../../phase80/facet/README.md) limits the four remaining ordinary columns to $D(h)=\min(32+4h,40+h-(h\bmod 2),48)$ edges. There are 13 holes altogether and 168 such edges. The possible sorted hole multisets and the total shortfall below the four bounds are

| Holes | Shortfall |
|---|---:|
| 1,4,4,4 | 0 |
| 2,2,3,6 | 0 |
| 2,2,4,5 | 0 |
| 2,3,3,5 | 0 |
| 2,3,4,4 | 2 |
| 3,3,3,4 | 2 |

At a one-hole tight chamber the four slots touching the hole are doubled and every other slot is single. Hence each ordinary count is nine. At a four-hole tight chamber the graph has 56 edges and even column counts. For the first multiset all four uncut ordinary counts must therefore be odd. Among the [remaining spectra](../../phase81/q4/ledger.json) the only such tail is $(41,41,43,43)$.

## Physical elimination

Reflect the two small axes so that the one-hole chamber is at A, with B along the 38 axis, C along the 40 axis, and D opposite. A 1+4 pair allows at most 21 joins by the [five-hole prism bound](../../phase69/quarter/Quarter69.lean) of 101 minus $36+44$. A 4+4 pair allows at most 20 by the six-cube bound of 132 minus $56+56$. Thus AB needs at least 18, CD at least 17, AC at least 20 and BD at least 19.

Normalize C by a common marked isometry, leaving 17 possibilities. Choose D from all tight four-hole images with CD bound at least 17. For that D, transport the list of B images with BD bound at least 19 from its normalized position. Retain every B,D pair giving the required sorted tail. To handle A, first put its single hole at zero and color its 28 single slots by sheet, avoiding a full ordinary square in either sheet. An uncolored edge that would complete a square in one sheet is forced into the other. This gives 272,400 colorings. For each of 16 locations of the hole, test AC by translating C to the coordinate system of A. On success translate A back. Consequently the B,C,D positions are unchanged. The code tests both required sums of link bounds and the conditions on simultaneous joins from the [earlier propagation argument](../../phase80/facet/README.md).

The ordinary opposite sheets each have 132 edges. In sorted near order their required counts are $(22,22,23,23,21,21)$ and $(25,23,21,21,21,21)$ up to interchange. They admit 2,048 and 6,144 labelled placements. Both orders enter the [matching test](../../phase81/q4/README.md), with omission budget 43 and required opposite designated count 37.

| Stage | Count including repetitions |
|---|---:|
| Quadruples meeting the four link bounds | 10,961,538 |
| Quadruples exporting a subset | 36,292 |
| Exported subsets checked in physical coordinates | 47,891 |
| Exports already meeting all six quotas | 30,548 |
| Far sheet pairs meeting the ordinary omission budget | 14,978 |
| Among these, pairs admitting 37 designated joins | 142 |
| Joint test passes | **0** |

## Scope and reproduction

[ledger.json](ledger.json) records the eight spectra containing both 38 and 40, their far-sheet alternatives and labelled masses. Its tight entries are zero-based indices compatible with just the sums of chamber spectra. In particular (2,2,3,6) allows only indices 3, 5 and 6. For the two families with total deficit two the location of the deficits is unrestricted here. These tables give necessary conditions only.

    python3 -B replay.py
    python3 -B replay.py --full

The first verifies the tables and small receipts. The second rebuilds the matching tools in a temporary directory, repeats the entire one-hole sweep and checks both stream hashes. Use Linux or WSL, GCC C++20 on x86-64 with AVX2 and BMI2, Python 3.11+ and the earlier project inputs. The recorded calculation ran in stages. The near sweep took 61.56 CPU seconds and 61.57 wall seconds, peaking at 89,460 KiB. The opposite CPU matching loop took 0.977 seconds, excluding setup. These exclude compilation, table generation and development trials. No GPU is needed. The catalogue coverage, propagation algorithm and computations are external to Lean.
