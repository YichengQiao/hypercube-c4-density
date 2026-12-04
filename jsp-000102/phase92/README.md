# Six changes within the two faces of any cut

yicheng qiao · 4 December 2026 · [PDF](paper.pdf) · [TeX](paper.tex)

In any square-free graph of the eight-cube with at least 683 edges, pick **any** cut. Making every square within the two seven-dimensional faces odd requires at least **six horizontal edge changes in total**. Keep the crossing edges fixed. No assumption about the direction distribution or the published upper bound enters this result. The proof combines Lean and a finite computer-assisted exclusion.

## Results and verification

| Paper statement | Lean names | Scope |
|---|---|---|
| 1 | Pure92.five | Actual graphs, at most five deletions, no insertions. Complete kernel proof |
| 2 | Cases92.classify, Cases92.upper | Kernel reduction to three mixed patterns. The upper bound takes their exclusion as a premise |
| 3 | Tight92.exactCost, Nil92.ledger, Fee92.cap | Two exact identities and a product bound for any repair. Complete kernel proofs |
| 4 | MixKernel92.all, Via92.four | Kernel proof for all 64 complete three-deletion, one-insertion formulas. Physical coverage is a premise of Via92.four |
| 5 | Flat92.each, Flat92.signature | First result takes finite exclusions as premises. Second proves the directional parity filter directly |

[The tournament argument](pure5/README.md) is implemented by Tournament92, Price92, Path92, Three92, Pop92 and Pure92. The kernel proof uses the charge of each vertex parity directly and needs no classification of forests.

| Removed / inserted | Configurations | Checked Boolean formulas | Certificate bytes | Detailed reduction |
|---|---:|---:|---:|---|
| 3 / 1 | 679 | 64 | 50,922 | [Geometry](../phase91/mix3/README.md) and [kernel refutations](mixkernel/README.md) |
| 3 / 2 | 6,455 | 370 | 293,548 | [Two insertions](three2/README.md) |
| 4 / 1 | 5,728 | 1,075 | 1,458,486 | [Four deletions](four1/README.md) |

These three rows cover all mixed cases up to five edits. **The map from actual graphs to the signed clauses remains external in all three rows.** The latter two rows use independent forward C proof checking. A fresh replay of every one of their certificates is logged in [three2-cold.txt](three2-cold.txt), [recheck2.txt](recheck2.txt), [recheck3.txt](recheck3.txt) and [recheck4.txt](recheck4.txt). The four-deletion calculation includes edits on both sides and a special case of three deletions in one square. The independent geometric audits also enumerate labelled placements. No unsatisfiability assertion about the entire eight-cube instance is made.

## Reproduce

Start from a checkout of the tag, in **jsp-000102**. The [standalone source](Standalone.lean) needs Lean 4.19.0, commit 6caaee842e94, and only its shipped libraries. [Main log](lean-main.json) is from an empty temporary directory with 26 axiom reports. [Modular log](lean-all.json) extends the earlier build tree to 415 modules. See [Via92](Via92.lean) and [via.txt](via.txt) for the separately compiled bridge to the 64 materialized formulas. The graph theorems use only propext, Classical.choice and Quot.sound. MixKernel92.all uses only propext and Quot.sound.

~~~
set -e
python3 -B phase92/check92.py --recursive
python3 -B phase92/main92.py --lean lean
python3 -B phase92/build_paper.py
~~~

For a clean modular build and the optional bridge, install Python 3.11+ with python-sat==1.9.dev25. Use the pinned executable. Linux shell commands follow. The actual modular and bridge builds used Windows Lean and Linux formula generation. See [mixkernel](mixkernel/README.md) for the split procedure.

~~~
set -e
tool=$(which lean)
work=$(mktemp -d)
python3 -B phase76/build76.py "$work/modules" --lean "$tool" --receipt "$work/build.json"
for i in $(seq 76 92); do
  python3 -B "phase$i/last$i.py" "$work/modules" --lean "$tool" --receipt "$work/build.json"
done
mkdir "$work/proofs"
python3 -B phase92/mixkernel/full.py --lean "$tool" --export "$work/proofs"
python3 -B phase92/mixkernel/combined.py --lean "$tool" --objects "$work/proofs"
LEAN_PATH="$work/modules:$work/proofs" "$tool" -j 1 phase92/Via92.lean
~~~

For external mixed-case verification use the same Python package, GCC and the pinned drat-trim in the checkout. The command without --record checks existing evidence. check92.py alone verifies accounting and file integrity.

~~~
set -e
python3 -B phase91/mix3/replay.py
python3 -B phase92/three2/geometry.py
python3 -B phase92/three2/replay.py
python3 -B phase92/four1/geometry.py
python3 -B phase92/four1/controls.py
for i in 2 3 4; do python3 -B phase92/four1/replay.py "$i"; done
python3 -B phase92/fullA.py
python3 -B phase66/native.py
~~~

## Direction A and 59 even squares

[Two full-A trials](fullA.json) split the [previous conditional model](../phase91/README.md) into D = 59 and D ≥ 61. The new redundant parity gates use the fact that the 64 squares of a fixed pair partition the edges in those two columns. The parity of their defect count equals that of the two edge counts combined. The same calculation works in dimension three, where all 875 count/defect queries are cross-checked. Both trials returned UNKNOWN at 250,000 conflicts each. [The 302-edge tests](one302/README.md) remove 369 and 371 opposite labels in the two previous 297-edge patterns. The counts remaining are 55,736 and 38,595. This census does not cover every possible face of A.

At D = 59 and minimum crossing incidence five, every axis achieving five has a shortest repair avoiding it. The [length 17 positive branch](five17/README.md), [zero-loss exclusion](flat17/README.md) and [six-edit shore](top17/README.md) are separate computations. See [length 15](length15.txt) for the other positive branch, parity filter, retained high shore counts, and complete replay commands. Minimum five remains open. No whole profile is excluded. B and C have no new full solver trial.

## Selected costs and limits

The clean single-file build took 245.00 CPU seconds with peak 3,495,440 KiB. The full 64-formula Lean builds and combined theorem used 174.47 CPU seconds. The second checks of the two new proof collections used 82.35 and 245.29 CPU seconds. Both full A trials together used 43.50 CPU seconds with peak 240,556 KiB. The two length-15 geometry and price runs used 358.84 CPU seconds. These are operation times, excluding some setup, exploratory trials and other audits. No paid computing was used.

[Witness and rejection controls](controls.json) refer to the [previously published 682-edge graph](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json). The [author and archive checks](sources.json) identify the versions. The [upper bound of 683](https://arxiv.org/abs/2611.27284v2) is cited with no complete Lean import. The earlier [53-defect exclusion](../phase81/) covers the requested 3,521 classes by native computation. The existence of a 683-edge graph and the conjectured direction of size at most 84 remain open.
