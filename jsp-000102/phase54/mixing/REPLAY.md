# Verification and dependencies

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

From this directory run the following commands with Python 3.10+ and Lean 4.19.0.

    python3 -B check.py
    lean -j 1 TwoFlip.lean

The finite replay enumerates all 6,651 ternary tables on one parity class for address dimensions 2, 3 and 4, and verifies all characters. Of these tables 24 mixed cases attain the local bound. Physical occupancies and all ordered two-coordinate translations are reconstructed directly; an integer Walsh transform verifies the triple-indicator identity on every orientation. A six-cube certificate (archive `phase53/restricted-audit/checked0.json`) has zero different-axis conflicts and 664 changes of triple status among 1,440 placements. Four positive-excess constructions are checked in dimensions 6, 8, 10 and 11. The 5,724-edge eleven-cube has minimum even distance six between parallel triples with different physical missing sides. [Deterministic results](checked.json)

The read-only repeat used 0.246 Python process seconds, 0.61 wall seconds and 16,796 KiB peak RSS. Windows Lean checked the file again in 1.813 wall seconds. The two Lean results cover the nonconstant-character crossing-count inequality and integer cancellation from the spectral boundary inequality to the minority load estimate. Both print only propext and Quot.sound. The Walsh expansion, geometry, random-face average, query coupling and column partition are paper proofs.

The Hamming distance-graph spectrum is classical; the manuscript derives the needed special case directly. [Brouwer et al., Hamming graph eigenvalues](https://www.sciencedirect.com/science/article/pii/S0095895618300285)
