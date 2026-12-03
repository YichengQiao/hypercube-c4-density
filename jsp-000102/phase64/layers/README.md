# Independent changes to both seven-cube layers

The optimum with the required 598 horizontal edges in the neighborhood of the first seed is **682**. It is **680** over all eight cuts of the second seed. The required horizontal spectrum is six 85s and one 88. An unrestricted pair of square-free seven-cubes with that spectrum and a common matching number of at most 43 would give a 683-edge A witness.

Start with the two seven-dimensional layers of a specified cut. Independently in each layer choose up to four of its 128 vertices and toggle every edge with exactly one end in that set. Then optionally toggle one arbitrary physical edge on each side. Impose square-freeness on the final two layers. Give them arbitrary independent cube isometries and optimize the complete set of connecting edges. Thus no coordinate column, period, sign pattern, crossing site or matching is fixed. The two finite vertex and edge edit budgets delimit the result.

| Input and cuts | Marked A-compatible placements | Smallest matching | Most connectors | Optimum |
|---|---:|---:|---:|---:|
| Stage 56 `pool-299-0.edges`, cut 7 | 3,352,116,736 | 44 | 84 | 682 |
| Stage 32 `best-682.edges`, all eight cuts | 22,879,170,304 | 46 | 82 | 680 |

Placements count the two labelled edit choices and a relative cube isometry. Different cuts and different isometries can yield the same physical graph. For the first seed exactly one counted placement attains matching 44. Its two layers are unchanged. The stored physical maximum uses a maximum independent crossing set. The negative control obtained by adding edge (39,167) to the input has the exact A profile and one full square. Both horizontal layers of the 679-edge witness `control-7-298-2.edges` have signatures missing from the combined stage 56/57 pool of 11,244 isometry classes. Of the two layers of the 680-edge second-seed witness, the 300-edge layer also has an absent signature. A signature hit alone does not establish isometry.

| First-seed layer sizes | Number of additional edge toggles | Placements | Minimum matching | Placements at that minimum |
|---|---:|---:|---:|---:|
| 298 + 300 | 0 | 13,165,568 | 48 | 37 |
| 298 + 300 | 2 | 1,072,975,872 | 47 | 90 |
| 299 + 299 | 0 | 229,611,008 | 44 | 1 |
| 299 + 299 | 2 | 2,030,862,336 | 48 | 8 |
| 300 + 298 | 0 | 5,501,952 | 48 | 30 |

## Completeness

There are 11,017,633 vertex sets of size at most four per side. Each coordinate square meets a vertex cut in even cardinality. Thus only squares of initially even occupancy can become full after the vertex operation. If there is a full square after this step, the optional extra edge must be removed from the intersection of all those full squares. If the square count is zero, any present edge can be deleted. Inserting a missing edge requires checking all six squares through it. These rules also cover dirty intermediate graphs. Low-cardinality pruning uses the largest possible opposite shore. For the first seed the unedited-gauge maximum on both shores is 300, so final size at least 297 suffices when generating both lists. Neither edited shore reaches 301. On the second seed `upper_exact` finds each one-shore maximum before the opposite cutoff is imposed. To improve a current lower bound of b one only needs to inspect intermediate shores having at least b edges. All final sizes relevant to 598 are retained.

For each profile its complement is determined once the heavy direction is named. Sorting the target counts and multiplying the factorials of the equal-count multiplicities gives the independent permutation count, followed by 128 translations. For each placement the permissible crossing vertices are independent in the bipartite intersection graph. König's theorem gives maximum size 128 minus the matching number.

The first seed and the smaller bins of the second use bit-parallel augmenting paths. The last three bins of the second seed comprise 21,563,127,808 placements. Group single-edge modifications of the same two underlying vertex cuts by their final directional profiles. If a matching in the two unedited parents has size at least 46 plus the number of deleted edges, at least 46 of these disjoint edges survive every member of the group. Addition-only edits cannot destroy this matching. All 463,383,040 groups in those three bins pass the test without individually pricing the edited pairs. The other bins include a physical witness with matching 46.

The witnesses are checked separately using labelled augmenting paths and an independent set disjoint from every common edge. We also count all 1,792 square occupancies directly. `results.json`, `mixed-extended.json` and `tail.json` give the per-cut, profile and placement records. `gallery.json` pins the six public inputs used for library comparison.

## Public reconstruction of the 11,244-class comparison

The 14,147 labelled comparison entries come from public inputs. The first 8,254 entries are the earlier seven-cube representatives. The next 5,760 are all 16 facets of each of 360 further eight-cubes. Another 133 entries come from edits of the two seven-cube starting layers. Some entries belong to the same isometry class.

The 360 stage-54 edit records are included here in `stage54-edits.json`, SHA-256 `370174589fd76719d78dcaad55ea7d927fcd912ae6b08243ff4adbf03f90f779`. They use exactly 188 parents. Each has a vertex-switch and residual-edge recipe in the public `tools/seed-recipes.json`. Applying those recipes to Minamo Minamoto's `verification/q8_odd_square_682.json` reconstructs the physical parents. The original author notice is in `third_party/notices/Minamoto-LICENSE.txt`. The other public inputs are `jsp-000102/phase60/tournament/representatives.txt.gz` and both `jsp-000102/phase57/layers/facet-{0,1}.json` files.

The verifier checks three byte-level SHA-256 values established with the older seedbook. The 188 parent words in increasing ID order, prefixed by their two-byte little-endian IDs, hash to `44274a8e2ce4ad38384d10d43e5e9846e72badee01161e1f3165ede1b27e8030`. The 5,760 derived 128-byte facets hash to `3c574ba355ae2c818e42a010a8135a0726031aa868de47d674f986cc27ae7485`. The entire ordered 14,147-entry array hashes to `1deb6a0cb3444e875f8d5e97c6dd74514eb8803b675f29e594916a3b67c5675f`.

## Replay

Run `python -B replay.py` for independent physical checks. For complete enumeration under Linux/WSL with Python 3.10+ and a C++20 compiler, run `python3 -B replay.py --full`, `python3 -B mixed_extended.py`, and `python3 -B tail.py` in this directory. Run `python3 -B gallery.py` for the public library comparison. Run `python3 -B portable.py` for an empty-directory test of all three stage-64 layer studies, or add `--full` to include the three complete neighborhood scans. These verification commands use the standard library and G++20 offline. The recorded three search runs, including compilation, took 35.781, 21.848 and 12.109 single-core CPU seconds. Their wall times were 38.789, 24.090 and 13.723 seconds. Peak memory was 179,380 KiB across the runs. The neighborhood excludes either seed from reaching 683 through the stated operations. Other starts and larger modifications remain open.
