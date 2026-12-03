# Two 299-edge shores are rigid under simultaneous recoloring and occupancy edits

Cut the graph in `source.edges` along coordinate 7 (bits numbered 0 to 7).
Both resulting subgraphs of the same labelled seven-cube have 299 edges.
Their directional totals are `85,88,85,85,85,85,85`. The 448 horizontal
edge slots include 42 empty slots, 214 singly occupied slots, and 192 doubly
occupied slots.

**Theorem (this labelled pair).** Keep each original single slot singly
occupied, with either shore allowed. Allow every original empty slot to take
zero or one edge and every original double slot to take one or two.
Suppose the resulting two shores are square-free and their combined
directional totals, in any order, are six copies of 85 and one copy of 88.
The two shores coincide with the original pair up to interchanging them.
Across the separating coordinate at most 84 edges can then be selected.
The displayed 682-edge graph attains the bound.

Both shores can change at once. Their individual edge counts, spectra,
colors, and edit distances are free inputs. The theorem puts conditions
on the multiplicity of each physical horizontal slot. It leaves open
graphs that can change a single slot's multiplicity, jump from empty to
double, or jump from double to empty. It is specific to the displayed source
and cut, including simultaneous isometric images. No general upper bound
of 682 follows.

## Derivation

Write P for empty slots newly occupied and D for double slots demoted to
single. The directional sum is still 598, so |P|=|D|. For each horizontal
axis d, let b_d be its old total and t_d its required total. Then

    |D in d| − |P in d| = b_d − t_d.

There are 109 physical seven-cube squares with one empty slot z and three
double slots T. If z is promoted, a double in T must be demoted, since
the plane of the selected edge at z would otherwise contain the full square.
Thus p_z ≤ sum_{t in T} d_t for 0/1 edit variables. Enumeration of all
560 embedded three-cubes independently confirms the same 109 minimal
monotone clauses at that local scale (`local.py`). For that check,
unrequired empty slots may remain empty, and unrequired double slots may
be made single. From any valid pair with more edges in those slots,
removing edges realizes those minimal occupancies.

To verify the exact prices, collect the 109 inequalities as A x ≤ 0
and the seven direction equalities as E x = b−t. For any λ≥0 and
any signed μ, every feasible x satisfies

    c·x ≤ μ·(b−t) + sum_e max(0, c_e − (λA + μE)_e).

Each archived price uses integers in a common unit. A negative right
side with c=0 proves infeasibility. On a binary split fixing x_e=v,
replace the corresponding maximum by v times its coefficient. To exclude
at least six promotions add the row −sum p_z ≤ −6. Each binary split
branches on both values of a previously unfixed physical slot. The plain
Python verifier regenerates all matrix entries and compares every strictly
negative leaf. The proof consists of five one-leaf certificates for heavy
axes 0, 2, 3, 5, 6, a six-leaf tree of depth 3 for axis 4, and a 41-leaf
tree of depth 9 excluding six or more promotions for the old heavy axis 1.

The remaining old-axis case has 974,982 candidate sets P of at most five
slots. For each P, enumerate D respecting its exact axis quotas.
At an unhit required triple, branch on each eligible edge and forbid earlier
options in later branches. Once all triples are hit, fill any remaining
axis quota in the same way. These branches partition every possible D.
This final enumerator uses no coloring or matching restriction.
The surviving (P,D) counts for 0,1,2,3,4,5 promotions are respectively
1,2,1,4,1,1. All labelled edits are recorded in `occupancy.txt`.

For each of the ten maps, discard seven-cube squares containing an empty
slot. In every other square, both colors must occur among its singly
occupied slots. Otherwise one entire shore square is occupied.
A square having exactly two single slots imposes opposite colors and
joins the slots in a graph. Color each component by parity, try both
orientations, and check all the other squares, fixing only the global
shore exchange. The sole admissible unordered coloring is the original
pair. The physical intersection in each of the ten maps has maximum
matching 44. The matching and an independent vertex set of size 84
certify the cross-bound directly: every vertical square is a common
horizontal edge with both endpoints used as cross sites.

## Replay

Use Python 3.10+ and a C++20 compiler on Linux/WSL. From this directory:

```sh
python3 -B replay.py
```

This default reconstructs the source and negative control, replays every
price leaf using integers, recomputes all 974,982 final cases, and solves
the ten colorings. Its only outside files are
`../../phase64/layers/physical.py` and
`../../phase64/layers/matching.hpp`. See `cold.json` for the actual
isolated replay cost and input hashes. `source.edges` has 682
edges and no four-cycles. `one-square.edges` adds the vertical edge at
vertex 39, has exactly profile A and has one full square. Both lists give
sorted vertex pairs and the verifier counts all 1,792 physical squares.
The first control has 12 two-edge squares, and the upper shore already
contains six of them. No odd-square assumption enters the proof.

An alternate earlier native census through seven promotions took 68.63
single-core seconds and recorded a program peak of 3,512 KiB. It tested
all seven candidate heavy axes and branched on an explicit common matching
when facing 44 disjoint edges. To repeat it use `python3 -B replay.py --full`.
The independent SAT route for small edit counts can be replayed with
`python3 -B sat_replay.py` (python-sat 1.9.dev25, GCC, and
`../../../proof/q6_recheck/drat-trim.c`). It reconstructs a necessary CNF
from coordinates, checks seven stored DRAT proofs, and covers at most
9 promotions for the original heavy axis or 13 for the other six.
Proof generation together with checking took 13.304 CPU seconds, 14.773
wall seconds and 116,960 KiB peak. A free-radius signed SAT trial limited
to 120,000 conflicts was inconclusive for the original heavy axis.
The integer proof above covers the full window independently of these
trials, DRAT files and solver packages.

The exact input above was taken from the team's stage-64
`layers/control.edges`; its SHA-256 is listed in `physical.json`.
The unchanged 682-edge graph and the 683-edge one-square graph are
controls. The new result is the full two-shore rigidity for this window.

## Lean kernel check

With Lean 4.19.0 run `lean Matching65.lean`. The file contains the ten
intersection masks and component-color words in physical sparse numbering,
slot 7x+d for the edge from x to x+2^d with bit d of x zero. It compiles in
an empty directory with the standard library. `lean_data.py` and
`lean_colors.py` regenerate the embedded data from the physical controls
and ten occupancy maps. Both comparisons run as part of `cold.py`.

* `Matching65.cross_le` proves that every legal choice of crossing sites
  on any of the ten masks has at most 84 sites. One matching of 44
  common edges works on all ten masks. The kernel checks its allowed edge
  coordinates and endpoint partition and proves the inequality for every
  crossing predicate. Its reported axioms are propext, Classical.choice
  and Quot.sound.
* `Matching65.source_count` checks 84 crossing sites in the original
  graph. Its reported axiom is propext.
* `Matching65.coloring_unique` proves that on every one of the 116
  component-orientation words of the ten boards, square-freeness forces
  the original labelled shore pair in one of its two orders. Each rejected
  orientation carries four occupied edges of an actual coordinate square,
  checked by the kernel. Its axioms are propext and Quot.sound.

The Farkas reductions, generation of the ten boards and the argument that
every physical coloring induces a component-orientation word are supplied
by the native replay and the proof above. Those steps remain outside
the Lean theorem. The isolated Lean run used 1.781 CPU seconds,
1.602 wall seconds and 417,264 KiB peak working set on Windows. The
ordinary native proof and physical data comparison in a fresh Linux
directory used 2.045 CPU seconds, 3.057 wall seconds and 113,704 KiB
peak including C++ compilation. See `lean-replay.json` and `cold.json`.

For a compact transfer include every primary and inherited file named in
`cold.json`, then add `cold.py`, `README.md`, `cold.json` and
`lean-replay.json`. Run `python3 -B cold.py` followed by
`lean Matching65.lean`. The seven compressed DRATs, `encode.py`,
`sat_replay.py`, `sat-replay.json`, and the earlier threshold-ten
tree `branch-old-10.json` are optional independent/earlier work.
