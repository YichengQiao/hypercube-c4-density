# The least directional defect count cannot be nine

This is a finite exclusion for **all** square-free 683-edge
subgraphs of the eight-cube with exactly 53 even squares.
A defect is an even-occupancy square. The conclusion is
that the smallest number of defects using any one direction
cannot be nine. It says nothing by itself about other
minima or other defect counts.

## Inputs and choice of a shortest repair

We use the preceding exclusions at minimum nine. They
leave only the split 18+26 on **every** minimizing axis,
and every facet normal to such an axis needs at least
four edits. See the [three-edit argument](../../phase80/copy/README.md)
and [three-site case](../../phase80/three/README.md).
The [stage-80 physical test](../../phase80/connected/README.md)
supplies further inputs. Every shortest repair to an
all-odd graph has length 15 and each edited edge lies
on at least one square with two or four edits. The
deletion, star and degree tests also use the universal
distance floor 15 and the exclusion of four-edge
transversals of empty squares. These preceding results
are not rechecked here.

Choose a minimizing axis and a shortest repair with
**fewest edits on that axis** among all shortest repairs.
Write $A,B$ for the horizontal edits on the 18- and
26-defect sides and $S$ for the sites with a vertical
edit. Their sizes $x,y,z$ sum to 15. We have $x\ge4$,
$y\ge5$ (a horizontal edit changes six horizontal
squares), so $z\le6$. Each horizontal degree at $S$
is at most two. A third incident horizontal edit
would make a full star flip shorten the repair or
tie its length while removing a vertical edit.
Elsewhere the maximum degree is four. Adjacent sites
of degree four must have their joining edge edited,
since the cut of the two sites would otherwise shorten
the word. These degree bounds apply to subsets too.

Put $R=\partial S$, $t=|E(S)|$ inside the seven-cube.
The crossing defect set is $A\triangle B\triangle R$.
Counting its size as nine and $|R|=7z-2t$ gives

$$|(A\cup B)\setminus R|+|A\cap B\cap R|=12-4z+t.$$

In particular $z=5,6$ are impossible since
$t\le\lfloor z^2/4\rfloor$ by bipartiteness.

## Three or four sites

Four sites require $t=4$, so they form a square.
The right side of the displayed identity vanishes.
With three sites and no link, it again vanishes.
Both layers then have exactly two edits per site.
In the 18-defect layer the required cancellation is
$(6\cdot6-18)/2=9$. Here cancellation is the sum
of half the edit counts per square rounded down.
The three individual two-arm stars give only three
units. Merging the stars gains at most one per pair
of sites, since each pair shares at most one square
and no square contains three mutually nonadjacent
sites. This gives at most six.

With a link the three-site distances are $1,d,d+1$,
$1\le d\le6$. Translation and axis permutation take
the nearer end of the link to zero, the other end
to one and the third site to $2^{d+1}-2$.
[shore.cpp](shore.cpp) places all zero, one or two
possible exterior edges up to axis permutations
fixing the sites pointwise, then enumerates every
horizontal subset on either side with the stated
degrees and exact defect count. It requires that
both subsets together use exactly the prescribed
exterior union and that their boundary overlap
matches the identity above. The four-site case
admits 56,640 placements and the three-site path
admits 2,382. None have least directional count
nine. The remaining three-site cases have no
placements. No propagation is needed here.

## Shorter shores

[upper.cpp](upper.cpp) implements the earlier
minimum-loss growth on a single horizontal facet.
The required cancellation for $n$ edits and $a$
defects is $3n-a/2$. Removing an edit of minimum
loss removes at most $\lfloor 2C/n\rfloor$ out of
cancellation $C$. The induced recursive lower
threshold is monotone in $C$. We discard excess
cancellation and violations of the degree-four
conditions, which cannot be remedied by adding
edges. Translation and permutation suffice for all
symmetry reduction. The 18-defect supports of
sizes 8, 9 and 10 are empty, leaving $4\le x\le7$.

For two sites [two.cpp](two.cpp) fixes the larger
horizontal word $B'$ (possibly from the 18-defect
layer), tries all unordered site pairs, and forms
$H=B'\triangle R$. We keep one decomposition per
isometry class of $H$. All square parities depend
only on $H$ and the other word $A'$, since switching
the vertex stars of the chosen layer at $S$ erases
the vertical edits and leaves $H$. Apply the same
seven-cube isometry to the other layer. Using the
retained decomposition then yields another shortest
word with the same minimum vertical count. Thus
the two-arm restriction still holds on both sides,
even if the site pair changed.

If $n=|A'|$, precisely $k=(9+n-|H|)/2$ of its
edits are outside $H$. Equivalently
$k=4+t-|B'\setminus R|$. Since $|B'|\ge7$ and
$|B'\cap R|\le4$, we have $k\le2$. The first
$n-k$ edits are any subset of $H$. Each exterior
edit is on an odd-edit crossing square and needs
a horizontal square shared with another edit by
positive loss. When $k=2$ the only encountered
case has $n=6$ and required cancellation nine
(checked by an assertion). At least one exterior
edit must share a square with the interior, since
otherwise cancellation is at most $\binom42+1=7$.
It can be placed first. The search over neighbors
of placed edits thus covers all cases. Each new
pair can add at most one cancellation, giving
the partial cancellation test in the program.

For zero or one site [last.cpp](last.cpp) places
the two horizontal words first. Write $u=|A\cap B|$.
With zero sites $u=3$. With one site $s$ the
crossing count gives $\deg_{A\triangle B}(s)=6-u$.
Both degrees at $s$ are at most two and positive
loss at the vertical edit excludes zero symmetric
difference degree there. Hence $2\le u\le5$.
If $u\le3$ the site must be a lower endpoint,
meaning a vertex incident to some edit in $A$.
Otherwise test all sites.

Fix $B$ up to isometry. Enumerate all images of $A$
containing the edge at zero in direction zero, using
all axis permutations and both orientations of a
chosen edit. Index these images by a second edge.
For each increasing pair of edges in $B$, map the
first to the distinguished edge and look up the
second. Keep placements only when these are the
first two common edits. This covers every allowed
relative placement. Test all directional counts
and require the known 18+26 split and four-edit
lower bound on both sides of every other minimizing
axis. Each degree-four star can be complemented
with length unchanged. Its unedited edges must
therefore also meet a square of even edit parity.
Only actual cube isometries identify final words.

## Results and reproduction

The stage-80 physical worker interprets each
15-edge word as the entire difference between
target and odd source. It tests possible deletion
masks without imposing any edge-count profile.
A depth cutoff retains the unresolved branch.
All 7,501,252 roles on 44,951 words are rejected
by depth 20, using 39,203,849 propagation nodes.
A clean build and run took 108.159 CPU seconds,
111.688 seconds elapsed and 171,604 KiB peak
child memory. The word counts include multiplicity
between separately tested rows. They count physical
edit supports, which need not have different
syndromes.

Run on Linux or WSL with Python 3.10+ and GCC C++20.

~~~sh
python3 -B replay.py
~~~

The program rebuilds all workers in temporary
storage, compares regenerated streams and counts
with [checked.json](checked.json), and prints CPU,
elapsed time and peak memory. These are native
exhaustive computations, not Lean proofs of
enumeration or propagation.
