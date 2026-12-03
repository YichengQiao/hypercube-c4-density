# A single crossing at distance seventeen

Fix a square-free 683-edge graph with D=57, distance 17 and an axis meeting one even square. The preferred repair has zero vertical edits. As in [phase 82](../../phase82/high/README.md), its two sides are one shortest eight-edit word and that word plus one edge. Their two even defect counts sum to 56 and differ by at most six. Thus the eight-edit side has 26, 28 or 30 defects. Try every insertion or erasure on the indicated seed side. The exceptional remote placement at D=55 with a zero hit on the short side is impossible since the hit here is d−25.

There are 3,542 normalized survivors of the explicit cut tests, or 2,070 classes of defect sets. Use the phase 82 seventeen-edit conditions on 4,243,699 deletion masks. There are 196 unresolved roles at depth 24. For these, tails.py builds the physical spin formulas of phase 57, checks their hashes and independently verifies all 196 stored DRAT proofs by drat-trim. The formula translation and coverage stages remain external to Lean.

Run in order on Linux/WSL with GCC and Python 3.10+.

    python3 -B geo.py
    python3 -B screen.py
    python3 -B tails.py

The stages took 5.04, 194.07 and 16.49 CPU seconds. Proof discovery used 7.71 more seconds. Only optional proof rediscovery (`--discover`) requires python-sat.
