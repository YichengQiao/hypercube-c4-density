# Three deletions and two insertions

No square-free graph of at least 683 edges in the eight-cube,
cut in any direction, can make both horizontal shores odd by
deleting three horizontal edges and inserting two. This statement
has no hypothesis about the eight column counts. It uses a geometric
reduction, small integer boards and 370 DRAT refutations. The
translation to Boolean formulas and the native computation are
external to the Lean kernel.

## Prices and equality conditions

Use the [phase-91 notation and folding identities](../../phase91/paper.tex).
Write G for the original graph, R for the odd horizontal repair,
M for its deletions, A for its insertions, U for their union graph
G∪R and T for the selected crossing positions. Let Q and Q' be
the total degree charges in R and its fold. Write Y for the number
of TT deletions and u for the number of non-TT insertions.
Here TT means both positions are in T. Let L count TT slots
with neither horizontal copy in G. Square-freeness excludes both
copies on TT. In R, full vertical squares minus vertical squares
with just the crossings equal 2−u−Y−L, by counting selected
horizontal copies on TT slots. Substitution into the folding
identity gives

    Q + Q' = 4 + 6p
    Q + p + 2(Y+u+L) + 4(|G|−683) = 6.

In either seven-cube, the original charge on one vertex parity
plus the folded charge on the other equals 1+3b for either parity.
The two nonnegative shore parameters b sum to p. In particular
Q+p is even and L ≤ (6−Q−p)/2−Y−u. This last bound is called
`spare` in the code. Horizontal full squares in U number F.
The union ledger gives 9+Q_U ≤ Q+Y+F. The scalar prices give
Q+Y ≤ 5, hence F ≥ 4.

## Every full horizontal square has one deletion

Each full square contains an insertion, since G is free, and an
odd number of deletions, since R is odd. Each pair consisting of
an insertion and deletion belongs to at most one square, so F ≤ 6.
Any horizontal square with three deletions is full in U by
oddness in R. Its fourth edge would have to be one insertion.
The other full squares would require the second
insertion. An edge outside this square with an axis in its plane
can be cofacial with at most one square edge (a parallel translate).
An edge along another axis can meet the plane in at most one vertex,
so is cofacial with at most two square edges. This gives F ≤ 3.
Thus each full square has one deletion and three retained R edges,
one or more of which are insertions. The three retained edges are
a blocker of the deletion.

Some deletion has two blockers. Each uses a different insertion,
since two edges on a square specify it uniquely. Thus the insertions
and all paid deletions, those with a blocker, lie in one shore.

## Why the third deletion is local

An unpaid deletion implies F=4 and both other deletions have
two blockers each. The scalar list reduces to
(Q,Y,p,u)=(5,0,1,0) or (4,1,0,0), with Q_U=L=0.
So every union degree is five or six. An isolated unpaid
deletion has both endpoint degrees in R at least four.
Their horizontal degrees sum to at most six, since otherwise
two transverse arms in R, and hence the third edge by oddness,
block it. Consequently both endpoints are joined and have
degree four. This is impossible when Y=0.

When Q=4 and p=0 the fold has charge zero and each shore
of R has charge two. Thus the unpaid deletion is on the other
shore, since otherwise all charges are on the insertion shore.
It is isolated, uses the unique TT deletion and has endpoint
degrees four. At a TT insertion endpoint meeting a paid deletion,
the R degree on the active shore is at most five. The paired degree
sum after folding changes by twice the incident TT deletions minus
twice the incident TT insertions, since L=0. If the opposite
deletion does not meet this position, the sum is at most
5+6−2=9. If it does, the sum is at most 5+4=9.
Yet the folded sum is at least ten. Hence no insertion meets
a paid deletion. The four pairings of paid deletion and insertion
are therefore all parallel translates. Their four distinct positions
in the six remaining coordinates realize a four-cycle. The
transverse arms of all four blockers are selected in R, giving
a full lateral square, contrary to oddness.

This proves that every unpaid deletion must meet a paid one.
The five edits are all on one shore.

## Geometry and degrees

Translate a doubly paid deletion to edge (0,1) and put its
two blocker axes at bits 2 and 4. Reflection in bit 1 and exchange
of the two blocker axes leave four choices of insertion roles.
An additional paid deletion lies on a square through an insertion.
For an unpaid one allow incidence with any paid deletion. Introduce
unused axes in order of first use. Enumerate the further full
squares and reject any forced additional full square or violation
of oddness. `geometry.py` independently generates every vertex
pair at distance one, all 672 squares, and all 9 × choose(441,2)
choices after fixing the first deletion and blocker axes. It
compares sets of edits and required edges with the expanded
normalized forms. Both enumerations allow a cofacial but unpaid
deletion even if not incident to another deletion.

| F | Normalized forms | Labelled forms after fixing the two axes |
|---:|---:|---:|
|4|307|3,484|
|5|20|256|
|6|1|12|

For a deletion xy, let n count transverse arm pairs both
absent in R. With b blockers, n = 6+b+T(x)+T(y)−d_R(x)−d_R(y).
Every incident pair of deletions contributes one such absence
on its common square by oddness. These contributions are distinct
because no square contains three deletions. Thus the total of n
is at least W, the sum of choose(m(x),2) for deletion degrees m.
Writing z for the number of deletions with both vertices unjoined,
expand q(d+m)−q(d) to obtain

    Q+Y+F−9 = Q_U+z+sum(n)−W.

The left side is at most two. Hence degrees of U are in 4..7.
Q ≤ 5 implies d_R ≥ 3. All charge away from deletion endpoints
also appears in U. `boards.py` enumerates degrees and crossing
bits on the edit endpoints. It uses the assigned R charges to
deduct from the reflected sector capacities of the fold. At a
joined site the opposite degree is at most six, or seven if
there is any unassigned charge. The change in paired degree sum
is at most twice the incident TT deletions minus twice the
incident TT insertions plus twice `spare`. If this leaves the
folded sum below ten, splitting the upper bound as equally as
possible gives a lower bound on its charge by convexity.

## Boolean decision and reproduction

The encoding follows [phase 91](../../phase91/mix3/model.py).
Use all sites touched by the compulsory edges and edits and
their neighbors. Keep every incident horizontal slot. Require R
odd on all fully visible squares, G free on the active shore and
TT copies in G to disagree except for at most `spare` slots
where both are missing. The reflected slots are computed by the
fold rule. Threshold literals count degrees and their exact
quadratic charges. A disjunction selects one endpoint assignment.
At every core site enforce the signed degree identity for a
shore paired to its own fold, an all-odd eight-cube. The sum of
the edge signs times the neighboring degrees minus four
(i.e. sign times (degree−4)) equals four. This follows by
cancellation of the two signed paths across each square.
All global constraints used locally are necessary even when
the remaining sites are omitted.

The 6,455 boards form 370 disjunctions. All were refuted with
Glucose4 and verified by forward checking in the separately compiled
C checker. The generation and verification command used 71.50 CPU
seconds, 72.42 wall seconds and 128,740 KiB peak child RSS. A
separate preliminary run used 25.01 CPU seconds on 310 formulas.
The geometric check used 0.39 CPU seconds. The archive is
293,548 bytes. The index binds source, boards, CNFs, DRAT traces
and the checker by SHA-256.

From this directory, use Linux or WSL, Python with assertions,
python-sat 1.9.dev25 and GCC. Supply the inherited
`proof/q6_recheck/drat-trim.c` at the project root.

    python3 -B geometry.py
    python3 -B replay.py

The second command regenerates the formulas and verifies the
stored traces against them. It does not invoke a SAT solver.
