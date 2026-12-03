# Complete the flat minimum-seven exclusion

Assume 683 edges, no full square, 55 even squares, minimum directional incidence seven and distance fifteen. This search picks up the [flat](../flat/README.md) geometry at shorter size six or seven. If **either** horizontal layer has a repair of length four, copying gives exactly the earlier 4+11 branch, since no whole repair can cost less than fifteen. Otherwise both minima are at least five, hence both horizontal defect counts are at least 18. Their sum is 48. Generate each pair of catalogues summing to 15 edits by the exact upper method, allowing degree four on both shores. The chosen words need not be independently shortest. 

The resulting two words must share four edits. We take the smaller catalogue by byte size and anchor a distinguished edge at zero. Run through each word, all axis permutations taking any one of its edges to direction zero, and both orientations taking one endpoint to zero. Index the complete rooted images by every possible second anchor. For each larger-catalogue word and each pair e<f of its edges, apply the inverse of one fixed isometry from slot zero to e. Use the transformed f to retrieve the partner. Require e,f to be the smallest two common addresses and require the full intersection size. Every relative placement is the composition of a transformation used to root the partner with this fixed move. This is the zero-vertical part of [last.cpp](../../phase81/five/last.cpp). It does not assume connectivity.

The charge and cut checks are as in [flat](../flat/README.md). When another minimizing axis gives a shore with four observed edits, copy to the 4+11 branch. For a shore of size five, transfer only if that axis also has zero vertical edits. The terminals do not exclude any labelled profile on grounds of direction parity.

2,286,162 input entries give 1,526,174 terminal words and 1,497,301 orbits in the independent check. No roles remain out of 137,761,650, with five requiring a deeper pass. Geometry, density and audit used 158.13, 1,976.90 and 107.25 CPU seconds. The independent audit checks every emitted word and the final quotient. The upstream catalogue, placement enumeration and pricing rules require the given mathematical arguments and native code.

~~~sh
python3 -B geo.py /tmp/fullrest84
python3 -B solve.py /tmp/fullrest84 --two
python3 -B ../audit84.py /tmp/fullrest84 rest
~~~
