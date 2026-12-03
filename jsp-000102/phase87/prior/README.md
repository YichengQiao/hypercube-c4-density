# Flat words in a minimum-five axis

Let $G$ be square-free on the eight-cube with 683 edges, 57 even squares and minimum directional incidence five. Assume its distance from the fully odd labellings is fifteen. A **flat word** is a repair of length fifteen containing no edge along a minimizing axis.

* No flat word can have shore sizes 5 and 10.
* If a flat word has sizes 7 and 8, then some minimizing axis admits a flat word of sizes 6 and 9.

These native computational conclusions cover all direction profiles. The second statement is a reduction to a different split. They do not require an exclusion of non-flat preferred words.

## Enumeration

Label the cut direction 7. In common seven-cube coordinates the two words have intersection size five, since their symmetric difference is the set of five crossing defects. Copying a shore repair of size $s$ gives a full repair of size at most $2s+5$, hence neither shore distance is below five. Each shore distance is at most ten, so each shore has at least eighteen defects by the [low-defect bound](../../phase81/five/README.md). The two counts sum to 52 and are even. Write $a$ for the defect count on the shore with fewer edits.

For 5+10, [the preceding calculation](../filters/README.md) handles $a\ge22$. We use the same enumeration for 18 and 20. At 18 we invoke [positive loss for every shortest word](../../phase85/zero/README.md). A slot meeting seven defects is forbidden in the word or as a new slot after complementing a star with four incident edits. At 20 no such preprocessing is necessary.

For 7+8, use the [earlier two-shore placement](../../phase83/pair/README.md) with all weights from 18 through 34. Fix the seven-edit side when $a\le22$ and the eight-edit side otherwise. Select the five common edits and add all allowed exterior edges on the opposite shore. Both sides allow degree four. Two early tests follow from positive loss. On the fixed shore the noncommon edits already have their final incident square parities. On the other shore the last inserted edge is noncommon, hence it must meet a previously odd horizontal square. If it meets none, all seven squares through it will be defects. The remaining isometry, incidence, copying, positive-loss and small-cut tests are those of phase83. The signatures merged by the code are literal transformed square lists. The resulting chart counts can exceed the number of distinct defect orbits.

Flipping a single address in both shores preserves flatness. The two word sizes change by $7-2d$ on each side, with $d$ the local edit degree. Flipping adjacent addresses $x,y$ changes each size by $12-2d(x)-2d(y)+4[xy\in W]$. Strict shortening is impossible. A tied change giving a smaller split transfers to 5+10 or 6+9. In addition, inspect every other axis of incidence five. If either horizontal subword has five edits, copying gives a flat 5+10. If the present word is already flat along that axis, a smaller split transfers immediately. Finally pick the smallest possible $a$ among all flat 7+8 representations at any minimizing axis. A strictly smaller $a$ for the same word along another flat axis rules out this choice. Equal values remain eligible.

## Physical tests

Use the [sole-addition prices and tied-star intersections](../filters/README.md). The faster implementation omits the previous weaker degree test, visits a multiply touched face at its first edited slot, and discards a new role before pricing if its restriction outside the star does not occur in the current list. None can lose a physical solution. The field search and earlier odd-source, distance and empty-transversal inputs are shared with the preceding calculation. The second depth limit is 48. Any surviving branch is retained.

Each geometric receipt records a seed count, SHA-256 of the ordered seed stream, intermediate counts and SHA-256 of the ordered word stream. Each compressed density receipt records consecutive blocks of at most 16,384 charts, counts and hashes of the ordered role and field streams, and all queries progressing to the second depth limit. The last list contains any final survivors. [physical.cpp](physical.cpp) independently constructs the 1,792 physical squares and checks each output word's validity, cut, weight, incidence and shore sizes. It verifies the outputs and does not establish completeness of the generators. The native search and catalogue coverage are outside Lean. The earlier `Sole87.price` proves the local arithmetic used in one filter.

## Results and resources

| Fewer edits | Defects on their side | Charts | Roles reaching the field test | Retried at 48 |
|---:|---:|---:|---:|---:|
| 5 | 18 | 1,020,430 | 7,748,432 | 21 |
| 5 | 20 | 3,036,358 | 5,424,728 | 53 |
| 7 | 22 | 442,929 | 3,480,762 | 31 |
| 7 | 24 | 1,044,634 | 7,678,731 | 9 |
| 7 | 26 | 1,080,833 | 6,976,281 | 47 |
| 7 | 28 | 968,365 | 1,996,198 | 10 |
| 7 | 30 | 251,395 | 106,292 | 0 |

The other seven-edit weights 18, 20, 32 and 34 give no charts after the transfers. All 171 retries failed. Geometry and density receipts sum to 523.89 CPU seconds for the two nested weights and 634.91 CPU seconds for the seven-edit weights. These totals omit compilation, separate pilots, physical checks and repeat checks. The run at seven-edit weight 28 resumed after 737,280 records at a prearranged budget checkpoint. Its CPU figure sums both parts.

Independent square-count checks covered all 7,844,944 outputs in 8.26 CPU seconds. [The clean sample replay](audit.json) took 20.62 CPU seconds including compilation. Original and faster role filters agreed on the 34,732-chart sample and on all 138 distinct retry inputs. All 171 final field outcomes and their node counts were reproduced. The entire field calculation was run once.

## Geometric controls

[examples.py](examples.py) contains literal 6+9 and 7+8 words from the respective phase87 streams. Each word has 57 defects, a unique minimizing axis of incidence five, and maximum edit degree three. Both have distance fifteen and neither admits a smaller flat split in a minimizing axis. They illustrate why geometric transfers alone are insufficient. These are parity patterns with no density assertion.

Indeed, two words giving the same square parities differ by a vertex cut. A strictly shortening cut in the eight-cube would have size at most 28 by parity. The smaller side $S$ then has size at most four by the cube edge-isoperimetric bound $|S|(8-\log_2|S|)$ and concavity. Thus the boundary size is at least $6|S|$, while at most $3|S|$ of its edges occur in the word. A shortening of either seven-cube shore to a word of size five or less (six or less for the second example) would likewise require a cut of size at most fifteen. Its smaller side has at most two vertices, giving the same contradiction.

## Reproduction

Use Linux or WSL, GCC C++20, x86-64 AVX2 and POPCNT, and Python 3.10+ with the older sources referenced by [filters](../filters/README.md). Run here.

    python3 -B replay.py --summary
    python3 -B replay.py --sample
    python3 -B examples.py
    python3 -B replay.py --nested
    python3 -B replay.py --pair

The default without a flag repeats the last two runs. The summary checks recorded continuity, retry lists and totals only. The sample recompiles both role implementations, compares 34,732 earlier pilot rows, checks both implementations on every retry word and repeats all final field decisions. The full runs rebuild geometry and density streams from scratch and repeat the physical audit. To include the earlier higher-weight nested groups, also run `python3 -B ../filters/replay.py`.
