# Every edit contributes to cancellation

For a square-free 683-edge graph on the eight-cube at exactly 53
even squares, **every** closest fully odd repair has 15 edits.
In addition to [connectivity](../broad/README.md), every edited edge
belongs to a square with two or four edits. The minimum number of
such squares through an edit is therefore 1, 2 or 3. This applies
without a direction-profile assumption. The remaining three cases
are open here.

## Candidate coverage

For an edit $e$ write $\ell(e)$ for the number of squares through
it with two or four edits. This is exactly the loss in cancellation
$C=\sum_f\lfloor |W\cap f|/2\rfloor$ when deleting $e$. Hence
$\sum_{e\in W}\ell(e)\le2C=52$, giving the upper bound three on the
minimum. Suppose an edit has loss zero. Its deletion leaves a shortest
14-edge word of cancellation 26. Regenerate the 6,052 prefixes of
the [disconnected analysis](../broad/README.md), whose digest is
checked. By connectivity the deleted edit shared a square with at least
one remaining edit. Enumerate all such extensions, retaining only
loss zero, and reject explicit shortening cuts. As in the
[earlier directional result](../prior/50.md), require
at most nine switches on each axis and at least five defects using
each axis. [last.cpp](last.cpp) computes the latter by counting
$15+6s_j-2C_j$ for each axis $j$, with $s_j$ its switch count and
$C_j$ the cancellation on squares using it. Grouping by actual
translations and coordinate permutations leaves 21,974 charts.

Use the deletion set $M=H\setminus G$ and addition set $A=G\setminus H$,
where $H$ is the odd source. A deletion needs two distinct private full
union squares, each with no other deletion. Otherwise restore it and
drop a single addition to obtain a square-free 683-edge target closer
than 15 to $H$. A private square has an odd number of additions and
therefore an even edit count. In particular only edges of loss at least
two can be deletions. The initial filter uses $5\le|M|\le7$, at least
$1+3|M|$ potential full union squares, and two potential private squares
per deletion. This leaves 2,908,222 roles.

## Two ways of changing a star

At any site $x$ incident to edits, consider the two odd sources $H$ and
the source obtained by complementing the star of $x$. Replace the
target star by the chosen source star. Let $b$ be the edge gain.
If $b\ge0$, every newly full square goes through $x$ and has exactly
one addition on its two far sides. Indeed both incident source
edges are now selected, so the two far source sides have opposite
statuses. One is unchanged selected and the other is a selected
addition.

At least $b+1$ distinct far additions must occur in the dangerous
squares. Otherwise remove those additions, padding with other
off-star additions to delete exactly $b$ edges. Enough additions
exist because the edited target now has $683+b$ edges and the
chosen odd source has at most 682. The resulting square-free
683-edge target has distance $15-d_W(x)-b<15$ from that source,
a contradiction. This argument uses the **universal** distance
floor, including for targets with different defect counts.

The unflipped gain is the number of incident deletions minus
incident additions, say $b_0$. The flipped gain is
$8-2d_H(x)+b_0$. The verifier uses a lower bound on each gain
and counts distinct possible far additions even when the near
spokes or unchanged far edge are undecided.

## Numerical verification and limits

The [original physical worker](../../phase79/lights/local.cpp) at
depth six retains 5,145 roles. With the two star tests at depth
twelve, 200 roles on 128 charts remain. Finally require the two
private squares to be actually full in the hypothesized union
configuration. At each addition $xy$, the number of full union
squares with just this addition is the number of original source
blockers. Check it against intervals for
$d_H(x)+d_H(y)-7+n_{xy}$, where $n_{xy}$ counts transverse
directions absent at both ends. At each edit endpoint also check
the signed source-field identity
$\sum_{y\sim x}(2H_{xy}-1)(d_H(y)-5)=12-2d_H(x)$
using intervals. Both identities are proved in the connectivity
argument. The last pass retains zero roles at depth eighteen.
At any limit a branch with no contradiction counts as surviving.

Run `python3 -B verify.py` with Python 3.10+ and g++ supporting
C++20 on Linux or WSL. It compiles six executables in a temporary
directory, recomputes all eight intermediate streams, and checks
their counts and hashes. The optional collection argument reads
precomputed streams and does not replace a full replay.

The result relies on the previous combinatorial and computational
bounds specified above. The new calculation is native and is
outside Lean. It does not decide whether 683 edges are possible.
