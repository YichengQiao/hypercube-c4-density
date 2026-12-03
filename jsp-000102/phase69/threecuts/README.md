# At most two light directions can have a twelve-hole side

**Result for profile (88,85⁷).** Every square-free eight-cube of this profile has at most two light directions along which one side contains exactly twelve missing heavy edges. By the earlier single-direction bound, at least five of the seven light directions have between thirteen and twenty-seven holes on both sides. The proof uses the complete 131/132-edge six-cube census and the other finite reductions listed below. Neither the existence of an A graph nor the existence of a pair of twelve-hole directions is settled.

### How the three-direction exclusion works

1. Orient each of the three chosen light directions so that value one gives its twelve-hole side. Their pairwise intersections have four or five holes. The first capacity calculation leaves nine unordered possibilities for their three pair intersections and triple intersection. [Eight-dimensional pair theorem](../quadrants/Paper69.lean) · [Triple prices and the separate four-axis bound](../fivecuts/README.md)
2. Count the edges along the other four ordinary axes in each of the eight rooms and across each of the twelve joins. Allow all labelled positions of the high six-cubes, using their marked directional information. The opposite shore always has at least 263 ordinary edges, by the 248-edge classification and its 6+6 cuts. The previous four–eight exclusion rules out a 38-edge column across a four-hole intersection. There are 420 numerical tables. Cell parity leaves 123. Matching the physical 247-edge near signatures against the surviving marked records leaves 109. Two distinct programs reproduce all these reductions. [Derivation and replays](BASE.md) · [Signed IDs and counts](geometry247.json)
3. Exactly 106 tables require a shore of 247 ordinary edges. The 32 distinct physical queries reduce to 120 fixed-mask, ordered-quota CNFs. Their DRAT refutations are checked in C and converted to signed LRAT. A genuine 299-edge positive control has the same directional counts as one chart. [Encoding, hashes and scope](PROOFS.md)
4. The last three tables have 246 ordinary edges on all three near sides. Rows 114, 256 and 384 require 23 joining edges in a region where two overlapping extremal six-cubes force at least 13+12=25. The oriented degree statistic gives these minima on all marked six-cubes. The separate check compares complete physical five-cube edge sets. [Proof, raw positive control and exhaustive scans](../three246/README.md)

### Lean theorem and evidence boundary

The [Triple69 module](Triple69.lean) reconstructs each of the three near signatures from every row's 8+8+12 physical count fields. `Triple69.manifest` verifies the sizes, the exact three exceptions and the necessary numerical pattern for the final obstruction. `Triple69.noCompatibleRow` combines `Holes68.Three247.noAssignment` and `Moment69.excludes` and proves that no listed row has the required compatible assignment. Its printed axioms are `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`.

For an actual graph to give a compatible assignment, the native census reduction must place it in the list of 109. A demanded 247-edge shore then supplies a satisfiable physical formula in its indicated chart bank. For the residual corner, extremal six-cube coverage, simultaneous relabelling and agreement on the actual common five-cube imply the hypotheses of the marked-degree test. These are the physical-to-table and physical-to-terminal arguments in the accompanying proofs. They remain external to this Lean theorem. In particular the 120 signed Lean refutations check formula membership and logical contradiction. The separate 87-case theorem for another seven-cube spectrum has a formal physical clause interpreter.

### Replay

On Linux/WSL with GCC and C++20, from the phase69 directory run

~~~sh
python3 -B threecuts/replay.py --receipt /tmp/three-native.json
python3 -B threecuts/bundle.py --lean "$LEAN" --receipt /tmp/three-lean.json
~~~

The [expanded lean-source.zip](lean-source.zip) contains all 14 Lean modules, the complete formulas, indexed cores, LRAT traces, both physical census inputs and the module order. It can be checked independently with Lean 4.19.0 and unzip alone.

~~~sh
work=$(mktemp -d)
unzip -q threecuts/lean-source.zip -d "$work"
cd "$work"
export LEAN_PATH="$PWD"
while IFS= read -r m; do "$LEAN" -j1 -DwarningAsError=true -o "$m.olean" "$PWD/$m.lean" || exit 1; done < modules.txt
~~~

For reconstruction from archived DRAT, the separate command `python3 -B threecuts/lrat247.py --lean "$LEAN" --export /tmp/three-120` checks the regenerated formula hashes and refutations. In a copy of the checkout, `python3 -B threecuts/bundle.py --pack /tmp/three-120 --lean "$LEAN"` can then rebuild the integrated archive. The two initial approaches to the 420-row projections share the upstream catalogues. Rebuilding those catalogues is described in the earlier release. [Independent census audit](../../phase64/censuscheck/README.md)

The 3,410,862-byte archive compiled from a fresh extraction in 36.984 CPU seconds, 48.534 seconds elapsed and 608,692 KiB peak process memory. The 120-CNF discovery with checking used 9.021 CPU seconds, and the separate DRAT-to-LRAT plus Lean verification used 33.126 CPU seconds. [Lean-only build](bundle-cold.json) · [Native public-tree replay](public-check.json) · [LRAT generation and source digests](lrat247.json)
