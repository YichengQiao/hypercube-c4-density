# High opposite seven-faces with a high lateral seven-face

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

Fix one of the ten high bottom graphs in the stage-53 physical catalogue and require its opposite top to be high as well. In a square-free eight-cube containing a third high facet, **exactly one lateral seven-face is high**. Given that a lateral seven-face is high, at most 12 of the 84 transverse six-faces are eligible for bottom types 0–6, 8 and 9. The maximum for bottom type 7 is 15. Every listed maximum is attained. The theorem concerns the ten specified high seven-types and their six-facet traces. Completions with zero high lateral faces lie outside this count.

The results below count physical tops with the bottom fixed. A top occurring over more than one bottom contributes separately in the total. An anchor specifies the location of a high lateral facet and its 64 vertical bits on that side.

| Bottom type | Candidate high tops | Compatible (top, anchor) pairs | Maximum eligible |
|---:|---:|---:|---:|
|0|7|14|12|
|1|91|148|12|
|2|25|48|12|
|3|69|104|12|
|4|108|155|12|
|5|138|234|12|
|6|226|382|12|
|7|203|329|15|
|8|213|368|12|
|9|37|74|12|
|Total|1,117|1,856| |

## Completeness

Choose a high lateral facet. Its intersection with the fixed bottom is a labelled six-cube. The stage-53 table lists every high extension across this six-cube, specifying all 64 vertical edges on the lateral facet and its full upper six-cube. To reconstruct the opposite seven-face, take each six-facet of each of the ten possible top prototypes and match that facet to this prescribed upper six-cube by a coordinate permutation and translation. Its other six-facet and the intervening 64 edges then determine the complete top. Either side of every possible normal was included among the 140 prototype cuts. Every isometry of a cube has this coordinate form. Labelled upper sections outside the original list of 116 canonical lower sections are explicitly included as matching targets. The procedure deduplicates equal physical tops only within a fixed bottom row.

Once the entire bottom and top are fixed, the selected vertical vertices must form an independent set in the common-edge graph of the two layers. Indeed, a crossing square at the common edge xy is present exactly when both verticals x and y are selected. All other squares lie in one of the two given square-free layers. Thus two candidate assignments can coexist exactly when they agree on overlapping prescribed verticals and the union of their positive verticals remains independent. Setting the unprescribed bits to zero realizes any mutually compatible family. This characterizes the graph on the whole eight-cube.

solve.py (archive `phase54/opposite/solve.py`) uses the exact six-dimensional isometry engine of the stage-53 audit and the labelled domain table. It enumerates mutually compatible choices of high lateral facets and optimizes eligible six-faces by maximum clique for each choice. [opposite.json](opposite.json) records ten full attaining graphs. In each record the bottom, top and vertical bits are given by `word`, `top` and `vertical`. Each horizontal word indexes seven directions in increasing order and then the lower endpoints in increasing order. The 128 vertical bits are indexed directly by vertex.

## Independent upper and lower checks

[independent.py](independent.py) reconstructs the upper candidates directly from the ten physical prototype graphs using Python. For six-face matches, it restricts possible permutations by degree statistics in each direction, chooses a source vertex with a rare local signature, and tries all possible image vertices. Both filters are invariant under cube isometries. Every surviving permutation and translation undergoes an exact edge-word check. This path uses the stage-53 option data for the lateral and transverse tests and shares no implementation with the new clique solver.

Among the 1,856 anchored completions, the program tries each possible second high lateral assignment. Zero pairs on distinct facets are compatible. To bound the number of transverse eligible faces, it counts every transverse cell that could extend the single anchor *in isolation*. This sum already gives the bounds shown in the table, without testing conflicts among the transverse cells. Finally, for each attaining graph it checks the top occurs in the independently rebuilt high catalogue, recounts all 98 cells and enumerates every one of the 1,792 physical coordinate squares. [Independent results](independent.json)

## Reproduction and cost

From this directory under Linux or WSL:

```sh
python3 -B solve.py
python3 -B independent.py
python3 -B check_shares.py
```

The first command needs Python 3 and a C++20 compiler. It uses [the fixed option table](../../phase53/price/physical.json), [the bit-word implementation](../../phase53/price-audit/domains.py) and [the exact six-cube orbit routine](../../phase53/price-audit/orbit.cpp). The second command uses the Python standard library, the fixed option table and the ten candidate witnesses. The recorded original runs consumed 1.446 and 3.518 CPU seconds with maximum resident sizes of 121,108 and 32,852 KiB. For the independent derivation of the input option table from the seven-dimensional high catalogue, see [the preceding exact audit](../../phase53/price-audit/README.md). Neither local calculation replays the upstream seven-dimensional classification of high graphs.

The third command independently derives all ten rational compensation fees and compares them to the [stage-54 terminal data](../bound/terminal.json). With s actual high lateral facets and opposite indicator o, exactly 1+s+o high occurrences share the eight-face. For o=1 and s=1 it uses the new cap. For o=1 and s≥2 the geometry is impossible. The other cases use the unrestricted stage-53 transverse bound. It evaluates the near-facet fee separately. Pass `--costs-only` to derive the ten fees without the terminal data.
