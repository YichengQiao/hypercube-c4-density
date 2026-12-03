# Distance fifteen at a seven-crossing direction

Assume a graph on the eight-cube with 683 edges, no full square, exactly
57 squares of even occupancy, and distance 15 from the labellings in
which every square has odd occupancy. Assume the least number of even
squares using any one direction is seven. The computation here tests the
case that **some shortest repair avoids a minimizing direction**. It
uses no direction profile. It does not address the case in which every
shortest repair uses every minimizing direction.

## Domain and reductions

Choose the minimizing direction as 7. A repair is the set of edges to
toggle. Its two horizontal words on copies of the seven-cube have total
size 15. Their symmetric difference consists of the seven crossing
defects, indexed by the horizontal slots. Hence exactly four slots
occur on both sides. Their horizontal defect counts sum to 50.

A repair on either shore of length $k$ can be copied to the opposite
shore, toggling the seven crossing slots on that shore as well. This
gives a repair of length at most $2k+7$ avoiding direction 7. Indeed,
all crossing squares then have odd occupancy, and each opposite
horizontal square has the same parity as its repaired partner by
summing the six face parities of a three-cube. Thus the two shore
distances are at least four and at most eleven. A shore of distance
four gives exactly the 4+11 split, since any cancellation in copying
would shorten the global repair.

Among all flat shortest words and minimizing directions, choose one
minimizing the smaller shore size $m$, then the defect count $a$ on
that shore. The [low-defect lemma](../../phase81/five/README.md)
implies $a\ge16$. If $m\ge5$, both shore distances are at least five
and both defect counts are at least 18. All counts are even because
each seven-cube edge touches six squares. The tested ranges are

| m | a |
|---:|---|
| 4 | 16, 18, 20, 22, 24 |
| 5 | 18 to 30, even |
| 6, 7 | 18 to 32, even |

For $m=4,5$ the smaller shore is itself shortest. Otherwise the
copying argument would shorten the repair or give a smaller split.
This permits degree at most three there. All other shore words allow
degree four. Degree five would shorten the word by a full eight-cube
star switch. Two adjacent degree-four vertices whose connecting edge
is absent also shorten the word, by the cut on that pair.

The simultaneous reductions apply for $m\ge5$. In any minimizing
direction a horizontal size four, a size five with degree four, or a
shore weight at most 16 gives a shore of distance at most four.
Transfer to 4+11. In other minimizing directions with a flat word we
can also transfer to a smaller split or the same split with strictly
smaller $a$. The test at $m=6,7$ transfers if a degree-four vertex in
the smaller shore is opposite a degree-three vertex. Switching both
stars preserves flatness and changes the lengths by $-1,+1$.

## Geometry

Use the exact [upper catalogue](../../phase81/axis/README.md) of the
larger side for $m\le6$ and both catalogues for $m=7$. Its target is
$3k-b/2$ for a shore of $k$ edits and $b$ horizontal defects. This is
the sum of the floors of half the square multiplicities. Early growth
uses the minimum-contribution deletion recurrence and cube isometries.
The [phase85 positive-loss result](../../phase85/zero/README.md) means
that on every shortest word each edit belongs to at least one square
with even edit multiplicity. An edit meeting no such horizontal square
must be common to both shores.

* At 4+11 take all four-subsets of the larger side. At 5+10 add a
  fifth, noncommon edit. Positive loss forces it to share a square
  with one of the four. The [phase84 enumerator](../../phase84/flat/README.md)
  permits all these placements up to renaming unused directions.
* At 6+9 take any four-subset containing the mandatory common slots.
  Insert two exterior edits $e,f$ outside the nine. If the subset
  marks $g$ horizontal squares, let $h_e,h_f$ count the marked
  squares through the respective edits. Let $\eta=0$ if they share
  no square, $1$ if their common square is unmarked, and $-1$ if
  it is marked. Then
  $a=g+12-2(h_e+h_f+\eta)$, and the losses of the two new edits are
  $h_e+\eta$ and $h_f+\eta$. Both must be positive. In
  [extra.cpp](extra.cpp) the first loop tries pairs with positive
  initial hits, starting with a largest hit. A zero-hit partner must
  be cofacial with $\eta=1$. The final loop covers two zero-hit
  edits with $\eta=1$. These cases are exhaustive.
* At 7+8 choose the smaller catalogue by byte size to index. In
  [anchor.cpp](anchor.cpp) root each of its edits at slot zero.
  Compose with all $6!$ permutations fixing direction zero and
  both translations preserving the unordered root. Choose a
  second common edge at its least address under this root group.
  Index the other two common edges as an unordered pair. On the
  other shore choose every four-subset, take the first two entries
  as the ordered anchors, and use **one** motion sending them to
  slot zero and the chosen minimum. After this simultaneous motion
  every compatible partner must be in the indexed set. Check the
  intersection size again to rule out extra coincidences.

The last two methods add the horizontal incidences and the ordinary
direction of every noncommon edit. Each final count lies in $[0,57]$.
The packed-integer test adds 121 to each byte and checks its top bit,
which is equivalent to a lower bound of seven. Raw additions and
subtractions implement linear combinations modulo $2^{64}$, and the
final counts fit in separate bytes. At 7+8 this interpretation is
needed only on pairs with intersection exactly four.

All groups then use [the earlier geometric tests](../../phase81/five/gauge.cpp)
for explicit shortcuts or zero-loss tied words and compare complete
transformed lists of defective squares. Each transformation is a cube
isometry. Incomplete tie breaking can retain extra representatives.
For a physical realization any retained word with the same syndrome
in the normalized frame is a shortest repair. Counts of processed
charts need not be counts of distinct isometry classes.

## Density and independent checks

The inherited [phase87 filter](../../phase87/filters/README.md) tests
every possible role as a deletion from an odd source or as an addition.
It uses the minimum distance and empty-square transversal results,
private full squares, degree prices for both source and union, and
compatibility at tied stars. The [integer field propagation](../../phase80/connected/README.md)
retains undecided roles when its depth limit is reached. The limits
are 24 and 48.

[fast.py](fast.py) splits the fifteen slots into blocks of seven and
eight. A full union square requires a deletion and an odd number of
additions. Ignore singly touched squares, which cannot meet both
conditions. On even-multiplicity squares the parity of additions is
the XOR of the two deletion parities. Give one unit to every
odd-multiplicity square and count the odd deletion parities in each
block on the remaining squares. This upper-bounds the number of full
squares. Subtract three times the block's deletion count from each
block price. Since $r$ deletions require at least $1+3r$ full union
squares, the two net prices plus the number of odd-multiplicity
squares must reach one. Precomputed cumulative bit sets skip only
masks failing this test or the inherited requirement $5\le r\le7$.
The original exact price and propagation still apply. Skipping
single-spoke restoration tests when no square carries four edits
cannot strengthen the filter. In fact the two private candidates
then require distinct sole additions.

[Parity88.lean](Parity88.lean) checks the abstract list inequality
as `Parity88.admissible` and the shared-square sign identity as
`Parity88.twoEdits`. Lean 4.19.0 reports `propext, Quot.sound` for
the former and no axioms for the latter. The physical correspondence,
input theorems, enumeration, field filters, and overall exclusion
are outside this Lean check.

For every emitted chart a separate loop builds the physical
1,792-square list, then checks validity of all edits, shore lengths,
positive losses, defect counts and minimizing incidence. This checks
the outputs. A separate [placement check](placement.py) compares
sampled inputs with the older two-anchor implementation. It undoes
the new coordinate motions and compares the literal sorted edit sets
before quotienting, with common elementary incidence, loss and degree
tests. All 4,338, 9,340 and 2,739 words agree at $(m,a)=(6,20),(7,22)$
and $(7,28)$ respectively. This exercises both choices of the indexed
shore and shares the upper catalogue. See [placement.json](placement.json).

## Results and reproduction

**No such graph has a flat shortest word at a minimizing direction.**
Every role failed by the second limit.

| Split | Charts | Roles sent to field search | Roles retried at depth 48 | CPU seconds |
|---|---:|---:|---:|---:|
| 4+11 | 7,545,216 | 10,401,159 | 103 | 707.91 |
| 5+10 | 7,999,480 | 13,282,813 | 102 | 617.87 |
| 6+9 | 9,199,210 | 14,634,259 | 26 | 752.25 |
| 7+8 | 8,686,557 | 12,463,805 | 7 | 620.26 |
| Total | 33,430,463 | 50,782,036 | 238 | 2,698.28 |

The totals include geometry, physical checks and field work using local
CPU. They exclude compilation, pilots and repeated checks. Maximum
reported child RSS was 1,041,500 KiB. The 4+11 calculation at
weights 18 to 24 used the phase87 role implementation. At weight 20
the complete 315,330-chart search was repeated with the new
implementation in 20.52 CPU seconds with identical recorded decisions.
The earlier and new role outputs also agreed on the 53,474-chart
weight-16 pilot. The [clean audit](audit.json) compared three role
implementations on 33,780 charts and all 192 retry charts and
reproduced all 238 deeper decisions in 29.54 CPU seconds. The
separate placement check took 13.38 CPU seconds. We ran the complete
domain once.

Use Linux or WSL, Python 3.10+ and GCC C++20 with x86-64 AVX2 and
POPCNT. Keep the earlier project sources from phase79/lights,
phase80/broad, phase80/connected, phase81/axis, phase81/five,
phase83/nested, phase84/flat, phase84/nine, phase87/filters and
phase87/prior. No GPU, downloaded data, or SAT package is needed.
Run in this directory.

~~~sh
lean Parity88.lean
python3 -B audit.py --summary
python3 -B placement.py
python3 -B audit.py
~~~

The summary checks block continuity and recorded totals. The default
audit recompiles in a clean temporary directory, regenerates four
small groups, compares three role implementations on those groups
and on all retry words, and reruns all depth-48 decisions. To perform
complete re-enumeration and field search, run

~~~sh
python3 -B replay.py --m 4 16 18 20 22 24
python3 -B replay.py --m 5 18 20 22 24 26 28 30
python3 -B replay.py --m 6 18 20 22 24 26 28 30 32
python3 -B replay.py --m 7 18 20 22 24 26 28 30 32
~~~

The `mMaAp1.gz` records contain the seed counts and hashes, generator
counts, physical checks, word hashes, and ordered blocks of up to
16,384 charts. Each block includes hashes of the role and initial
field streams and a literal list of the deeper queries. Periods above
one are pilot samples only and are unnecessary for the full commands.
