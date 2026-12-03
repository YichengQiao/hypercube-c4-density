# Balanced holes in the 52-column equality graphs

Every square-free Q7 with 300 edges including 52 in one distinguished direction has exactly six of its twelve missing vertical addresses on each side of every ordinary coordinate cut. Its two Q6 layers have 124 horizontal edges each. Its set of missing vertical addresses has a unique nonzero translation period, of Hamming weight five or six. This period concerns the hole set, and need not stabilize the entire graph.

The proof uses the [complete 74-class enumeration](../near248/README.md). The distinguished direction is uniquely heaviest. A cube isometry carrying one such graph to another therefore acts on the six address bits by a signed permutation, with a possible additional interchange of the two heavy layers. It preserves the balances and carries each period to its coordinate permutation. Hence verification at all 74 listed representatives suffices, conditional on completeness of that enumeration. The Lean results below apply to the physical representatives. Their deployment for every equality graph uses the earlier geometric reduction and native DRAT refutations.

| Chart | Number of representatives | Nonzero period as a decimal 6-bit word | Hamming weight |
|---:|---:|---:|---:|
| 9 | 12 | 47 | 5 |
| 14 | 6 | 63 | 6 |
| 55 | 20 | 31 | 5 |
| 91 | 20 | 63 | 6 |
| 261 | 16 | 63 | 6 |

For both period-five cases, the coordinate left out of the period has 44 incident-direction edges. The independent Python check confirms this additional statement.

## Consequence for the original eight-cube

Suppose a profile-A graph has a light cut with 12 near heavy holes and 248 near ordinary edges. For each of the other six light coordinates, both halves of the **whole** heavy-hole mask then contain at least 13 holes. If the ordinary near column has weight 44, each whole half contains at least 15. In particular the original light cut is the only light cut having a 12-hole side.

Fix an ordinary coordinate of weight q in the near facet and either bit value. The far side of the original cut contains 262 ordinary edges, of which 85−q have that direction. The two halves in the far side therefore sum to 177+q horizontal edges in the five remaining directions. Let n be the number of far holes on the chosen half, X its horizontal count and Y that of the opposite half. Two Q5 layers give Y≤112. For n≤6 we have X≤104 because the Q6 prism has at least 26 vertical edges and hence at most 130 edges in total. For n≤8 we have X≤108 by the general Q6 extremal value 132. Since q≥40, n≤6 would give X+Y≤216<177+q. When q=44, n≤8 would give X+Y≤220<221. The six near holes in the chosen half give the two stated bounds. [Q5 and Q6 numerical inputs](../../phase68/next12/README.md)

## What the kernel checks

Balance69.balanced counts addresses x directly using their physical coordinate bits. Balance69.uniquePeriod tests every possible nonzero XOR translation on all 64 addresses. Balance69.sheets counts selected edges in the two heavy layers from their endpoint bitmaps. Each of these depends only on propext and Quot.sound. Balance69.otherCuts verifies the preceding deduction for an arbitrary listed representative, ordinary coordinate, bit value, and integers n, X and Y satisfying the displayed prices and identity. Its printed axioms also include Classical.choice. The three prices and the physical total are explicit hypotheses. No classification or DRAT check is embedded in these Lean theorems.

## Clean replay

Run the following from this directory with Python 3 and Lean 4.19.0.

    python -B replay.py --lean /path/to/lean

The script verifies the physical data independently, copies the two Lean sources to an empty temporary directory, sets LEAN_PATH there and compiles in order. Only Std and ../near248/Atlas69.lean are imported. The Python check reads ../near248/classes.json.gz and ../near248/catalogue.json.gz. The recorded clean Windows run took 6.239 and 4.630 wall seconds for the two compilations. replay.json records source hashes, version and all printed axioms.

