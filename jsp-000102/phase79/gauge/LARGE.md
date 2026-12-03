# Choosing a pair of repairs or locating a large pivot

[The first three modules](README.md) give the pivot and stitching results. Two more modules allow the choice of repair pair to depend on its geometry. The dimensions and physical edge counts refer to the same eight-cube.

Given three distinct axes $i,j,k$, take an odd-shore repair for each axis with fewer than 64 edits in total. Fix a vertex potential whose cut realizes the discrepancy between the repairs for $i,j$ along the six directions avoiding them. On any of the four corresponding six-cubes write $r$ for the smaller of the two potential class sizes. Then one of the following holds.

1. A full odd labelling exists within the sum of the two repair costs.
2. In some six-cube the discrepancy boundary has size **strictly less than $2r$**.

This is `LargeChoice79.dichotomy`. The Lean statement uses twice the undirected boundary, so the strict comparison there is to $4r$. Under the negation of the second case, independently choosing the smaller potential class in each six-cube gives a pivot set whose total size is at most half the discrepancy. Stitch by discarding the larger shared edit set. The third repair rules out uniform even parity on $ij$ as in `One79.cheaper`.

`Large79.full` proves summation over all vertex labels is equal to summation by walking through any permutation of the eight directions, from any vertex. `Large79.splitAxes`, `regions`, `directions`, `belowHeat` and `belowLine` allow independent accounting of the eight five-cubes and three distinguished directions. `Large79.payment` gives a local deficit inequality for a six-cube of pivot mass 22 through 32. On splitting it along a distinguished axis into two five-cubes, let their masses be $a,b$ and let $p_5$ be the edge boundary lower bound. Then
$$
(16-p_5(a))_+ + (16-p_5(b))_+\le |a-b|.
$$
The right side costs at least that many boundary edges across the split. Hence a ledger that covers every boundary edge can pay for both deficits from that axis. The statement on a ledger counts oriented incidences, so the target per five-cube is 32. This inequality alone does not assert an upper bound on the number of such chambers.

After compiling the modules in the earlier instructions, use

    lean -j 1 -o "$BUILD/Large79.olean" Large79.lean
    lean -j 1 -o "$BUILD/LargeChoice79.olean" LargeChoice79.lean

The two builds using compiled imports took 5.47 and 1.24 seconds elapsed. The main theorem axiom reports list only propext, Classical.choice and Quot.sound. The modules contain no custom axioms or native decision calls.
