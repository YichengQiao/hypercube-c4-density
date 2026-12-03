# Positive cancellation loss at 57 defects

Let $G$ be a square-free 683-edge subgraph of the eight-cube with 57 squares of even occupancy. Assume that its distance from the fully odd labellings is 15. In **every** nearest repair, each edited edge shares a square with a positive even number of edited sides (counting itself). This computer-assisted exclusion has no direction-profile or minimum-axis restriction. It does not exclude all targets with 57 defects.

## Reducing to fourteen edits

Write $H$ for any closest fully odd labelling, $W=G\triangle H$, and $r=|H\setminus G|$. We use the [phase83 omission argument](../../phase83/pair/README.md), including its external inputs. In particular the universal distance floor of 15 for square-free 683-edge targets, the empty-square lower bound nine and transversal lower bound five apply here as well. The source has at most 682 edges, so $5\le r\le7$. Each deletion has at least two private full squares in the union. Such a square contains just one deletion and an odd number of additions. Thus any zero-loss edit $e$ is an addition. Removing it leaves 14 edits $P$ and 50 odd-intersection squares, because the seven squares through $e$ each had odd intersection with $W$. Every subset of a nearest repair is shortest for its own parity data.

For a word of size $i$ let $c$ be the sum over squares of the floor of half the number of edited sides. For $P$ this is $(7\cdot14-50)/2=24$. Removing an edit decreases $c$ by its loss (the number of incident positive even-intersection squares). The sum of losses is $2c-2t$ where $t$ counts triple-edit squares. Always peel a minimum-loss edit.

## A shorter enumeration

At size 14 the smallest loss is at most three. At size 13 the cancellation thus satisfies $c\ge21$. Suppose the cancellation is 21 and minimum loss three. Call the edits of loss three red and the rest blue. There are at least ten red edits, so the positive even-intersection squares have at least 30 red incidences and at most 12 blue. Some such square has two red edits. Removing one reduces the loss of the other to two, since distinct edges can share at most one square. Thus even if cancellation falls to 18 at size 12, we can reach size 11 with at least 16. For the other values of the two minimum losses the ordinary average bound suffices.

Moreover we can restrict the size-12 case $c=18$ to physical maximum degree two. Indeed it requires two successive losses of three. At size 14, if two red edits share an even-intersection square we instead peel one and then lose at most two. Otherwise the blue incidence count dominates the red count. The total bound 48 now forces exactly eight red and six blue, no triple squares, and every positive even-intersection square contains exactly one of each color. Three edited edges at one vertex would give three pairwise cofacial edits, impossible with two colors. This bound on vertex degree persists upon removing edges.

[The generator](bank.py) allows **all** minimum-loss ties of three at sizes 13 and 14. Elsewhere it can minimize a secondary score on the pair of endpoint degrees. From size 11 downwards the standard recursion subtracts the floor of twice the cancellation bound divided by the current size. The cube isometries, maximum degree four and explicit shortening cuts are inherited from the [earlier peeling search](../../phase80/broad/). Counting neighbours gives an upper bound on the cancellation increase. The output of 685,854 prefixes is a covering family which may include nonshortest words.

## Two exhaustive tests

When $e$ meets no prefix edit on a square, the [isolated endpoint charge](../../phase83/pair/Alone83.lean) reserves at least four total source charge units, at least three on one shore and one each in the target and union. It excludes $r=7$. All visible constraints, including the allowance for a hidden payer in the switched-star exchange, are [as in phase83](../../phase83/pair/README.md). We reuse its projected worker with defect count 50. At depth 24, 6,412,363 deletion masks reduce to 15 after 10,832,113 nodes. [Depth 48](tails.json) closes these 15 in 49,466 nodes.

Now normalize the complete list of 50 odd-intersection squares by a signed permutation. Store each prefix in the same coordinates as its list. For the same normalized target and the same omitted position $e$, **every** prefix $P'$ with this list is available. Indeed the word $P'\triangle\{e\}$ has the target parity data. It has size 15, since a repeated edge would yield size 13. It too must be shortest. The same $e$ has zero loss and must touch $P'$ by the isolated exclusion. Thus we may **intersect** eligible position lists across aligned prefixes. This is a statement about positions, with no identification of deletion masks on different prefixes. Imperfect normalization can retain extra groups. Equality is always checked on the full transformed square list.

[Grouping](groups.json) starts with 21,087,620 touching positions, of which 20,995,584 respect the degree bound. Of 139,490 normalized lists, 118,937 have a nonempty intersection, yielding 976,047 words. [A separate computation](control.cpp) reconstructs the mapped square key of every prefix and checks the allowed positions by scanning all 1,024 geometric edges. It shares the grouping and coordinate maps. The copy bound and incidence floor one remove nothing. Explicit shortening cuts leave 975,729 words. Comparison of complete lists of 57 transformed squares leaves 706,402 test entries. Recomputing all roles for each representative covers arbitrary targets with those parity data. The [full worker](price.py) uses the [phase84 lookup](../../phase84/one9/README.md).

All 18,752,948 masks in the touching branch fail by depth 24 after 36,893,144 nodes.

## Reproduction and trust

The archived stages took 374.32 CPU seconds in separate runs. This includes 75.08 for the prefix bank, 121.98 for the projected depth-24 tests, 0.69 for the deeper tests, 8.41 for grouping, 14.87 for the control, 8.47 for projection and 144.80 for final rejection. The bank used 396,296 KiB peak child RSS and 36,866,381 bytes of temporary output. Separate worker compilations, Lean and discarded pilots are additional. Two earlier bank trials ended after roughly 120 and 128 CPU seconds, and a placement trial after roughly 32. The archived stages ran individually. The summary command was also tested.

From this directory on Linux or WSL with Python 3.10+, GCC C++20 and x86-64 AVX2, run

    python3 -B replay.py
    python3 -B replay.py --summary
    lean -j1 Peel85.lean

The first command regenerates the inputs in temporary storage and checks hashes, counts and empty tails. The second checks receipt coverage only. Lean 4.19.0 verifies Peel85.adjacent13, Peel85.exception14 and Peel85.schedule under explicit incidence/counting premises using only standard axioms. The identification of those premises with physical cube edits, native enumeration and density rejection are outside Lean. No solver proof is required by this computation.
