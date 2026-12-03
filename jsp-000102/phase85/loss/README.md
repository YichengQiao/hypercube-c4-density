# Five edits through at least four defects

Suppose a square-free 683-edge graph of Q8 admits a 15-edge repair W to all-odd square occupancies. Then **at least five distinct edits each lie on at least four even squares of the original graph**. There is no restriction on direction sizes or D. We use the earlier external distance floor 15, defect floor 57, and the [positive-loss computation](../zero/README.md) solely at D=57. All conclusions using the native census remain computer-assisted.

## Comparing losses on nested sets

Write C(W) for the sum of floor(t/2) over squares with t edited sides. Thus 2C(W)=105−D, so C(W)≤24. For an edit e write L(W,e) for the number of incident squares with an even number of edits. This is the number of odd-occupancy graph squares through e. Choose eleven edits U with L(W,e)≥4 if possible. On a square with k edits in U and t in W, charge each U side once if k or t is even. This costs at most floor(k/2)+floor(t/2), including at k=0. Summing yields

$$44\le\sum_{e\in U}\max(4,L(U,e))\le C(U)+C(W).$$

[Subset85.unionBound and Subset85.core](../Subset85.lean) prove the nested-set bound and C(U)≥20 directly on eight-cube graph predicates. The Lean odd-square sum counts eight flags per square, the edge sum two ends per edit. [Exchange85.replace](../Exchange85.lean) implies each subset of a shortest word is shortest for its parity data.

## Finite check

The [minimum-loss enumeration](../../phase80/broad/peel.cpp) starts with one edge. At size i, peeling a smallest loss removes at most floor(2C/i). The residual lower threshold is monotone in C for i≥2. The inverse tests all minimum-loss extensions up to isometries including unused-coordinate permutations. Degree above four or two adjacent degree-four vertices on an unedited edge permit strict shortening. The 31 words at size eleven are checked against the displayed bound and all strictly improving cuts on up to six multiple-incidence sites. Only one remains. It has C(U)=20, forcing C(W)=24 and D=57. It has seven losses four and four losses three and no square with three or four edits.

Every edit in W has positive loss by the separate D=57 check. Total loss is 48 minus twice the number of three-edit squares. The eleven high losses and four positive losses already cost 48. Thus they are exactly four and one respectively, and there are no three-edit squares. Each deficient U edge needs a new even square, previously containing just itself. These four different squares consume all four outside edits, one per square, since each outside edit pays just once. None can share another square with any edit. The direction-independent extension check gives 2,712 words. The complete [role and field checker](../unit/solve.py) tests 141,024 assignments. None survives at depth 24.

Run `python3 -B count.py` in this directory on Linux/WSL with GCC C++20. Regeneration and role tests took 1.53 and 2.79 CPU seconds. The native census, cutting and final field tests are outside the Lean kernel.
