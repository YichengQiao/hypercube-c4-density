# An upper bound independent of the earlier density assumptions

At $D=57$, minimum crossing count one or three and distance at least seventeen, a square-free eight-cube graph has **at most 681 edges**. The [separate audit](AUDIT.txt) records the geometry, weakened worker and the certificate translation.

Use the phase-85 [radius calculations](../../phase85/radius/) for distance at least 19. At distance 17 take the 2,070 one-crossing patterns, the 95 vertical patterns at three and 862 horizontal patterns at three left after the two role-free sweeps in [triple17](../../phase85/triple17/). Do not use its later, stronger role checks.

Reprice the 3,027 entries without fixing any edit roles. The first six plans leave 35. Additional plans leave 22. Trying more than the first feasible elimination order leaves 16. A failure of any attempt retains the row. [Scalar replay](scalar.txt) recomputed the successful decisions of all 3,011 eliminated patterns without byte clipping.

Assume the desired size is at least 683. The union of the target and odd source has no empty squares, so it must have at least $1+3r$ full squares, where $r$ counts deletions. At least one deletion is necessary to hit the full squares. The odd source has at least $666+2r$ edges and has charge at most $25-3r$ on either bipartition side. This follows from the signed adjacency identity or by counting wedges on each parity shore. Thus $1\le r\le8$. Allow every such role with enough possible full squares, including those with unnecessary deletions. In particular the new worker omits the private-square test, the minimum number of empty squares, the deletion floor five and all exchange tests. There are 61,410 masks, and 123 remain after depth 22. We verified all their [DRAT proofs](proofs.gz) with drat-trim. D is odd and therefore so is the edge count. This improves the resulting upper bound 682 by one.

## Replay on Linux

To regenerate the inputs, first compare the complete phase-85 one, arms and triple17 geometry with their sealed receipts. For a fresh full replay of the two earlier horizontal price passes and the role-free steps, use the commands in the phase-85 triple17 report. The following block recreates the required representatives and checks every successful new plan with the original scalar worker, regenerates the weakened decisions and verifies all proofs.

    python3 -B ../../phase85/triple17/geo.py /tmp/small86
    python3 -B ../../phase85/triple17/key.py /tmp/small86
    python3 -B verify.py /tmp/small86

Only receipt verification runs with `python3 -B verify.py . --summary`. To reproduce the intermediate unsuccessful attempts run finish.py, deep.py and best.py with the same directory argument, in this order. The last search uses the best order when FIRST_FIT is unset. Discovery of new DRAT proofs is unnecessary.

The successful-only repeat with compilation, scalar checks, weakened decisions and DRAT replay used 67.71 CPU seconds. The three discovery sweeps and weakened tests used 144.58 CPU seconds plus separate tool builds. Discovery and checking of 9,371,636 bytes of DRAT text used 5.01 and 10.24 CPU seconds initially. Compiled workers, the correspondence of their counters to the physical problem and the DRAT checker are external to Lean.
