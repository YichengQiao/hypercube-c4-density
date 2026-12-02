# Independent audit of physical extension domains and joint maxima

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

In the order of the ten seven-dimensional roots, the transverse maxima are **24, 40, 29, 36, 39, 36, 35, 35, 29, 33**. Requiring one or two high lateral faces leaves these maxima unchanged. At three high lateral faces only roots 1, 3, 4, 5 and 9 (zero-based) remain, with maxima 35, 36, 35, 36 and 33 respectively. No root permits four. These are exact finite maxima under the stated catalogue definitions.

## Rooted domain reconstruction

We read ten 448-bit words from [the stage 46 catalogue](../../phase46/high/overlap.json). Increasing free axes and all choices of fixed bits yield 84 five-dimensional and 14 six-dimensional sections per word. For every possible extra coordinate in the seven-cube we extract its crossing edges and opposite section, including zeros. Axis-major indexing deletes the axis bit from the lower endpoint. All 980 incidences, their vertex and edge indices and their bottom words match the [source table](../price/physical.json).

The C++ program represents a graph by a complete vertex truth table of the incident edge in each direction. Coordinate permutations act on both inputs and direction indices. For each permutation, a Gray-code traversal flips one input bit between successive translations. Exact equality of all directional tables identifies every matching bottom word. At each match the same signed permutation transports the crossing set and the opposite graph together. The image of the origin and the permutation of incident axes specify all cube isometries. Both normal orientations occur in the original marked sections.

| Base dimension | Sections per root | Bottom words | Initial extensions | Isometry matches | Distinct labelled extensions |
|---|---:|---:|---:|---:|---:|
| 5 | 84 | 488 | 1,252 | 7,660 | 4,384 |
| 6 | 14 | 116 | 134 | 811 | 355 |

The two independently generated sets of (vertical bits, opposite edges) agree entry by entry with the archived ones.

## Frontier proof

Freeze the 448 bottom edges, leaving 128 vertical and 448 upper edges unknown. Enumerate all 1,792 physical square perimeters. A fixed absent edge discharges a prohibition. Drop fixed present edges from each other support. What remain are top perimeters and the three unknown edges above each selected bottom edge.

An option specifies all ones and zeros on its face. For each bit build the sets of option IDs requiring one and zero. Exclude pairs requiring conflicting values and pairs at the same position. For every forbidden physical perimeter enumerate all divisions of its remaining edges into two nonempty parts. If an option requires the first part and another requires the second, exclude that pair.

For each proposed frontier value at side depth s, seek a strict counterexample with at least one more transverse position. Choose s compatible side options in increasing order of ID. A clique in the remaining graph takes at most one option from each independent color class. Branch by choosing a candidate and retaining its common neighbors, or passing the candidate. The remaining color count bounds the branch. At terminals check the union of required ones on all physical perimeters, including obstructions shared among three or more options. A genuine graph would occur as a clique. A consistent terminal union that passes all physical tests can be completed by setting every unspecified bit zero. We also exhaust the first side depth above the stated frontier. No strict counterexamples survive.

Every [frontier witness](../price/joint.json) passes independent physical-square checks and has the required number of matched transverse and lateral positions. The deduction of a numerical density bound from these maxima and the treatment of the other parameter k are separate upstream arguments.

## Replay

Run from this directory on Linux or WSL with Python 3.10+ and a C++20 compiler.

    python3 -B replay.py

The C++ program is compiled in a temporary directory. Both deterministic receipts are regenerated and compared. The complete replay used 5.297561 child CPU seconds, 6.391087 wall seconds and 121,396 KiB peak RSS.
