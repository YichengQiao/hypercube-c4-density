# A sharp bound for two seven-dimensional shores

**yicheng qiao · 3 December 2026** · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Source versions and times](sources.json)

**The exact maximum is 682 in the following class.** Choose any axis of Q₈. Start from any two Q₇ graphs having odd occupancy on every square. Keep arbitrary subsets of their edges, insert at most one more edge on the two sides combined, and choose the joining edges freely. Require the final graph to be square-free. The upper bound and its attaining example are verified in the Lean kernel. This result applies to all direction profiles. There is no requirement on the parity of squares crossing the cut.

Equivalently, a square-free graph with at least 683 edges would, on **every** cut, require at least two deletions to make both shores odd, no matter how many edges are added. [A 680-edge graph](distance/control.json) already lies outside the theorem on all eight cuts. Thus the condition leaves a genuine unresolved class. We did not decide the unrestricted problem or the conjecture that some column has size at most 84.

## Stronger mathematical supplement

The [two-deletion argument](plus/README.md) extends the sharp upper bound to at most **two** deletions and arbitrary additions. It is a mathematical proof with an independent audit. The extension from one deletion to two has no complete Lean theorem. The manuscript confines its sharp theorem to the one-deletion class.

The proof at 683 also excludes larger sizes in this class. After deleting to 683 one can keep the same odd horizontal target and reset its crossing edges to match the smaller graph. The number of required deletions cannot increase. [A 679-edge example](plus/audit/outside.edges) is outside even this larger class on every cut.

Four SAT proofs check only the last arrangement of the two-deletion argument. Their standard-library checker replays reverse unit propagation. The separate audit enumerates the positions of two removals and feasible local incidence patterns. The commands below need no paid service or solver.

~~~sh
python3 -B plus/check.py
python3 -B plus/audit/audit.py
python3 -B plus/audit/positive.py
~~~

## Lean statements and proof dependencies

| Paper | Lean names | Scope |
| --- | --- | --- |
| 1 | Deletion75.sharp, Original75.sharp | Sharp upper bound and existence at 682 in the stated class |
| 2 | Balance75.identity | Every Q₈ edge set and every axis, including graphs with full squares |
| 3 | Repair75.cost, Repair75.sparseRepair, Deletion75.twoDeletions | Any horizontal repair with crossing edges unchanged |
| 4 | Exact75.exactCut, Exact75.allAxes | Every square-free Q₈ graph |
| 5 | Facet75.top39 | A profile, 51 heavy edges and 248 ordinary edges on a facet, conditional on three finite premises |

The first four results use only Lean 4.19.0 and its standard library. The printed axioms are **propext, Classical.choice, Quot.sound**. No solver, native reduction or external extremal-number hypothesis enters them. [Core75.lean](Core75.lean) defines the actual undirected edge addresses, all coordinate squares and the edge count over lower endpoints. The [compatibility theorem](Original75.lean) typechecks the sharp statement with the previous graph, free and edgeCount definitions. The optional import chain for that theorem is larger. It adds no axioms to the result.

The 682-edge input belongs to [Minamoto](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json). A Python program checks equality of the reconstructed and original edge sets. [Witness75.lean](Witness75.lean) uses one 256-bit integer to specify the graph. It counts all edges by kernel reduction and proves the square condition by the general [gauge identity](Gauge75.lean).

In the Lean identity, each physical square is counted eight times. The factor comes from the two direction orders and four corners. In [Repair75.lean](Repair75.lean), delta g r counts added edges and delta r g counts deletions. The repaired graph is allowed to contain full vertical squares. The construction of the auxiliary flipped graph and the directed counts are in [Fold75.lean](Fold75.lean).

## Source-only replay

From this directory in the tagged repository, set LEAN to the absolute path to the Lean 4.19.0 binary. Choose new build directories. No third-party Lean packages or project object files are needed for the main result.

~~~sh
python3 -B verify75.py
python3 -B witness75.py
python3 -B clean75.py /tmp/cube-main75 --lean "$LEAN" --receipt /tmp/lean-main75.json
python3 -B clean75.py /tmp/cube-all75 --lean "$LEAN" --receipt /tmp/lean-all75.json --full
python3 -B build_paper.py --output /tmp/paper75.pdf
~~~

For a minimal independent check, copy only the eleven Lean files named below into a new directory. No Python, network, solver or earlier project release is needed in this mode.

~~~sh
export LEAN_PATH=.
for name in Core75 Fold75 Degree75 Balance75 Bound75 Gauge75 Witness75 Repair75 Exact75 Sites75 Deletion75
do
    "$LEAN" -j1 -o "$name.olean" "$name.lean" || exit 1
done
~~~

The final two declarations printed by the last module are Deletion75.twoDeletions and Deletion75.sharp. See [lean-main.json](lean-main.json) and [lean-all.json](lean-all.json) for source digests, exit codes, timing, peak memory and printed axioms. We compiled the full build in stages within the same initially empty directory. The main build was repeated separately.

## Native checks and supporting results

For the Python and C++ checks use Linux/WSL, Python 3.12, g++ with C++20 and [pinned Python packages](requirements.txt). The small checker and the full independent mixed construction replay are included in check75.py. The large 613-class near and far computations have separate commands. No full-profile UNSAT proof is present.

~~~sh
python3 -B check75.py /tmp/checks75.json
python3 -B decision75.py --emit /tmp/formulas75
~~~

* [Independent fold verification](construct/) covers 64 physical flips and all 2,902 legal Q₃ patterns. A separate [small-repair argument](construct/SMALL-REPAIRS.md) studies stronger restrictions for A and B. Its final local arithmetic is checked by Arm75.impossible_of_counts. The complete argument is outside Lean.
* [Distance tests](distance/) compare XOR consistency with brute force on Q₃. On the 680-edge control the eight minimum deletion counts are 3, 2, 2, 2, 3, 2, 2, 3. Nineteen explicit contradictory cycles and compatible upper repairs certify these numbers.
* [Facet exclusion](near/) treats (51,248,38) in (88,85⁷). Two implementations cover 613 near classes and 1,309 ordered far quotas. The complete censuses and atlas coverage are external to Lean. Facet75.top39 uses Quarter69.UpperInputs, Terminal73.top and Facet75.top. For ordinary totals 246 and 247, the earlier bound [38](../phase74/) still applies. The 247 pilot gives estimates only.
* [Hall constraints](global/) preserve existence at every fixed direction vector. Strict75.strongIff permits a prescribed parity majority in each axis. In columns of size at least 64, every nonempty preferred set of missing edges must have strictly more distinct selected parallel blockers. Normalization can change a signed facet or a square syndrome. Model75.covers applies the facet theorems **after** normalization. The forest encoding uses only the preferred Hall constraints and majority. The combined formula adds exact implications for 51 and for 51 with ordinary total 248. Two trials at 80,000 requested conflicts each returned UNKNOWN. See [decision.json](decision.json). The CNF translation is not formally verified.
* [Mixed construction search](mixed/) uses 50 distinct labelled source faces. Each side can alter all edges incident with the four vertices of an arbitrary coordinate square. All relative placements and crossing-edge sets are allowed. Two enumerations give 682 for this family. [An exported edge list](mixed/n5.edges) achieves it. No new isometry class is claimed.

## Measured costs

| Component | CPU seconds | Peak host memory |
| --- | ---: | ---: |
| 11 main Lean modules | 12.87 | 419,548 KiB |
| 155 Lean modules including legacy imports and auxiliary results | 677.21 | 1,569,996 KiB |
| A facet branch, main and alternate calculations | 160.3 | 574,832 KiB |
| Preliminary ordinary-total-247 placement counts | 45.9 | See near/ |
| Two mixed construction runs and principal checks | 77.7 | About 305 MiB |
| Combined A SAT probes including generation | 6.71 | 187,948 KiB |

Some checks overlap. These are component costs. The near/far calculation used the local GPU. Device memory and aggregate wall time were not measured. The [integration log](checks.json) includes the original positive and negative controls and the phase53 ledger. The [external upper bound of 683](https://arxiv.org/abs/2611.27284v2) is cited and has no closed Lean import here. No cash award or priority claim follows from this release.
