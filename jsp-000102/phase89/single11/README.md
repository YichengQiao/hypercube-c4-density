# Minimum incidence eleven with one vertical edit

Consider any square-free 683-edge graph on the eight-cube with exactly
57 even squares, minimum directional incidence 11, and minimum distance
15 to an all-odd edge labelling. Invoke the [exclusion of flat shortest
repairs](../eleven/). Suppose a shortest repair uses exactly one edge in
some direction of incidence 11. Over **all** such directions and repairs
choose the smallest possible size $n$ of the smaller horizontal list.
This calculation excludes $n=5,6,7$. The cases $n=3,4$ are treated
[separately](../lower11/). No directional edge profile is assumed.

## Generating the placements

Put the distinguished direction last and let $A,B$ be the horizontal
edits at addresses in the seven-cube, with $n=|A|\le m=|B|$,
$n+m=14$. For equal lengths choose the smaller horizontal syndrome
weight on the $B$ side. Their weights $a,b$ sum to 46. The cut at
either endpoint of the sole vertical edit gives a shorter repair or
a flat shortest repair if the endpoint has at least three horizontal
edits. Thus the two horizontal degrees there are at most two.

Write $R$ for the seven-slot star at the address $x$ of this edit,
$k=|R\cap B|$, and $L=B\triangle R$. Since $|A\triangle L|=11$,

$$
 |A\setminus L|=n-5+k,\qquad |A\cap L|=5-k .
$$

In particular $3\le n\le7$. All three values $k=0,1,2$ occur in
the output. The generator takes every site modulo permutations of
terminal coordinates unused by the entire fixed list $B$. In those
coordinates the ones of $x$ can occupy the lowest positions. When
$k=0$ at least one selected interior slot must touch $x$ by
[positive loss](../../phase85/zero/) of the vertical edit. At any
other address the two horizontal degrees cannot both equal four,
since switching the two endpoints then shortens the repair.

The [minimum-loss generator](../../phase81/axis/upper.cpp) supplies
every eligible fixed list up to isometry. A horizontal list of size
$l$ and weight $s$ has cancellation $3l-s/2$, the sum over its
squares of half the edit multiplicity rounded down. Each pair shares
at most one square. The driver checks that for $l=5,6$ cancellation
above $7,9$ respectively is impossible, up to the trivial upper
bound $\binom l2$. It also recomputes the [minimum cancellation
on each sublist](../pair11/limits.py) of the three densest types.
Consequently all even $b$ from $46-6n$ to $30,28,22$ respectively
are tested, including empty groups.

## Pruning and density

Every exterior edit has **odd** crossing multiplicity, even if the
slot lies in both $R$ and $B$. Hence its required positive loss
comes from a horizontal square. In a final even square of multiplicity
$q$ with $p$ edits already placed, the number of remaining exterior
edits there is at most $q-p\le2(\lfloor q/2\rfloor-\lfloor p/2\rfloor)$.
Summing charges all remaining exterior edits. This works even before
the interior list is complete.

For $l$ exterior edits still needed and cancellation $c$ still due,
some next edit has instantaneous loss at least
$\lceil(c-\binom l2)/l\rceil$. Indeed, each other insertion changes
that loss by at most one. The search takes the first eligible edit
in pool order belonging to the intended subset, disallowing earlier
eligible siblings thereafter. It tests up to four exterior edits.
At any stage, $l$ remaining edits can add at most $l+6t$ to an
axis incidence when $t$ of them lie along that axis. A deficit
above $l$ requires one such edit and a deficit above $l+6$ requires
two. When the summed requirements exhaust the remaining count, only
required axes can be used.

For each axis $j$ and either horizontal side, let $s$ count the
edits whose crossing square has even **edit** multiplicity. Then
copying that side across with the crossing syndrome gives a flat
repair of length $v_j+2s$. It must be at least 15, and at least
17 when $v_j=11$ by the flat exclusion and parity. A different
minimizing axis already carrying one edit and a smaller side shorter
than $n$ contradicts the choice of $n$. These tests require no
exclusion of directions carrying two or more edits.

The remaining steps use the [earlier cut and physical syndrome
checks](../eleven/) and [role and field propagation](../../phase88/flat/).
Equality of the entire transformed square list allows a single
representative to be tested. The counts below may include isometric
duplicates across or within groups.

| Smaller size | Fixed lists | Retained charts | Charts with roles | Roles | Field nodes |
|---:|---:|---:|---:|---:|---:|
|5|60,649|1,306,105|136,916|584,891|472,429|
|6|15,198|1,337,315|102,419|428,551|271,979|
|7|36|633,755|61,031|205,746|133,637|
|Total|75,883|3,277,175|300,366|1,219,188|878,045|

Every role was refuted at the first propagation depth of 24.
An independent physical scan verified all the emitted words and
found 586,582, 1,263,592 and 1,427,001 at $k=0,1,2$ respectively.
The split and unsplit role implementations agreed on 12,992
deterministically sampled inputs. A separate completion algorithm
sorts by instantaneous loss and uses a fresh list of all 1,792
squares. For one positive interior choice at each of the nine
$(n,k)$ pairs, it agreed on **every physical completion**, including
301 completions when four exterior edits were required.

## Reproduction and trust boundary

Run from this directory with Python 3.10+, GNU C++20 and AVX2 on
Linux or WSL. The following commands only read the archived files
and write builds and large streams in a new scratch directory.

~~~sh
set -e
python3 -B check.py
t=$(mktemp -d)
python3 -B sweep.py "$t" prep
python3 -B audit.py "$t"
for n in 7 6 5; do
  python3 -B sweep.py "$t" geom "$n"
  python3 -B sweep.py "$t" density "$n"
done
python3 -B check.py "$t"
~~~

The first command verifies contiguous block accounting only. The
remaining commands rebuild the native executables and reproduce
the recorded hashes and decisions. Geometry and density cost
395.03 and 72.15 CPU seconds respectively, with some fixed lists
and binaries reused. All-word scans and scalar role samples cost
10.88 CPU seconds. These totals exclude compilation, pilots and
the separate clean repeat of size seven and all nine exterior tests.
The stored maximum child RSS was 280,500 KiB.

~~~sh
build=$(mktemp -d)
(cd ../nine && lean -o "$build/Flat89.olean" Flat89.lean)
LEAN_PATH="$build" lean Single89.lean
~~~

Under Lean 4.19.0, `Single89.placements` proves the exterior count
and range for abstract Boolean lists with the stated star, length,
intersection and crossing counts. `Single89.reserve` proves the
cancellation reserve for any set of designated edits satisfying
positive final even-square incidence. They use only standard
axioms. The physical interpretation, complete enumeration, earlier
exclusions and density decisions remain outside these two theorems.
The alternative exterior comparison is sampled.
