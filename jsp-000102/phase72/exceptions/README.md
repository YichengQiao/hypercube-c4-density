# Three physical exceptions to the first matching order

The primary search on near graphs of ordinary size 246 left these three pairings after its first matching and triple-charge order. The zero-based source indices in the `small-all` coloring list are 650718 and 650719. [boards.json](boards.json) records the two literal near rows and the three ordered far pairs. [pack.json](pack.json) contains actual matching endpoints, common exposed sites and the 562 selected edges in each partially specified eight-cube.

| Chart | Near index | Left | Right | Far | Triples | Upper bound on joining edges with 36 far heavy edges |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 650718 | 27 | 15 | 27 | 5 | 82 |
| 1 | 650719 | 27 | 14 | 27 | 7 | 81 |
| 2 | 650719 | 27 | 14 | 27 | 5 | 83 |

Number the distinguished axis 7 and the joining axis 6. The four six-cubes at offsets $0,128,64,192$ are the two near layers and two far layers in that order. Each ordinary axis is represented by 32 bits indexed by deleting that axis from the binary address. Selected near heavy sites are the 52 non-holes. In the partial eight-cube a set bit at $8x+d$ selects the undirected edge in direction $d$ with smaller endpoint $x$. The three crossing sets still to be chosen each have 64 sites.

Each matching edge is common to the two six-cubes on either side of the corresponding crossing set. One of its endpoints must omit the crossing edge. Each marked site is selected in the near heavy direction, so at least one of its three remaining crossing edges must be omitted. No marked site lies on any of the three matchings. Each charge thus pays for a different omitted edge in the space of 192 possible crossings. Subtract the four charges and 36 required far crossings to get the displayed upper bounds.

## Proof scope

[Exceptional72.lean](Exceptional72.lean) imports [Paper72](../Paper72.lean). It represents the three inputs by actual occupied eight-cube edge addresses. It verifies the three matching partitions, corresponding selected edges in both layers, disjointness from the marked sites and the strict capacity contradiction at target 85. Adding edges to a seed preserves the common-edge relations and cannot lower the triple charge. The exact fixed-axis decomposition of the real joining and heavy columns is checked as a finite list identity.

* `Exceptional72.allPacked` constructs `Paper72.packing (Frame72.board g 7 6 false) 85` for every graph extending any one of the three seeds.
* `Exceptional72.partialExcludes` directly rules out a square-free extension with at least 85 axis-6 edges and at least 36 far axis-7 edges.
* `Exceptional72.excludes` rules out every square-free profile-A extension with 12 near heavy holes.

Both printed theorem reports contain only `propext`, `Classical.choice` and `Quot.sound`. The concrete numerical checks use `decide +kernel`. The matching algorithm, the identity of the source rows and the fact that these are the only three exceptions in the primary run are external to the Lean theorem. In particular, no claim about the other entries of the large scan follows from this file alone.

## Replay

On Linux or WSL with Python 3 and a C++20 compiler, rerun the CPU scan on the two archived rows and compare its three unresolved placements. The bank is reconstructed from the 132-edge atlas. To compare the original near indices, pass `--src /path/to/small-all`.

~~~sh
python3 -B extract.py
python3 -B pack.py
~~~

The first command instruments a temporary copy of the primary scanner. The second uses physical endpoint addresses and an independently ordered augmenting-path routine, checks all 1,792 squares of each partial graph, and verifies the actual matching edges. The first successful attempts occurred at orders 1, 1 and 2.

Use a Python interpreter on the same platform as Lean. After the project build through `Paper72`, pass one or more directories of prerequisite object files.

~~~sh
python -B replay.py --lean /absolute/path/to/lean --path /absolute/path/to/objects
~~~

The driver binds the Lean source to the literal records, then compiles this module in a fresh temporary directory against the existing imports. It does not recompile those imports. CPU extraction took 5.189 seconds. [lean.json](lean.json) records the fresh-module build on Lean 4.19.0 for Windows, 7.313 CPU seconds, 7.538 elapsed seconds and peak memory of 1,198,908 KiB.
