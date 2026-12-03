# Refinements for the four-vertex case

[STARS](STARS.md) removes the even-square restriction in the light-triple conclusion. The separate direct test below is retained for the two lowest defect counts.

For a hypothetical square-free graph of profile $(88,85^7)$, **at most two axes have horizontal distance 10**. This conclusion holds for any number $D$ of even squares.

When $D=53$ or $55$, **every triple of light axes has total horizontal distance at least 31**. In particular the seven light distances alone sum to at least 75, since after the smallest three the four remaining costs are at least 11.

Both claims use the [five-site exclusion](NEXT.md). A zero-distance cut in a tied light triple would give a full repair confined to one light column, incompatible with the mixed parities of the other columns. After the earlier reductions the relevant triples thus have four colored sites.

## Mixed triple of distance-ten cuts

Three light cuts of cost ten have already been excluded. In the remaining case, colors 5 and 6 are the two singleton light classes and 7 is the heavy double class. Up to permutations and translations the vertices of the common-direction square are $0,1,2,3$, with colors $5,7,7,6$. All four square edges are edited, so the two singleton vertices are opposite. The twelve prescribed core edits consist of the square and the eight distinguished spokes. There is one exterior edit in each distinguished axis.

For $r=5,6,7$ deletions from the full odd source, the union must contain at least $1+3r$ full squares. Each full square contains a deletion and an odd number of additions. Let $z$ be the number of exterior deletions. On the core alone, bound potential full squares by counting squares meeting a core deletion and an odd number of core additions. The four internal edits must have odd deletion count by source oddness. The maxima for 1 through 7 core deletions are
$$3,6,9,11,12,13,13.$$
Each exterior edit shares at most one square with a core edit. Squares meeting no core edit require a pair of exterior edits of opposite roles and contribute at most $z(3-z)$. Adding this and three to the core maximum at $r-z$ leaves only $r=5,z=1$. This case needs both contributions at their maxima.

The three exterior positions must therefore each meet a core square. The lists have lengths $17,17,14$. In none of the 4,046 triples do two pairs of exterior edges share squares outside the set of squares touched by the core. [mixed10.py](mixed10.py) verifies the small core maxima, single-square intersection property and last observation by integer set operations. This eliminates the case regardless of $D$. It requires the earlier four-cover obstruction to ensure $r\ge5$.

## Light triples at 53 and 55 defects

The [parity argument](NEXT.md) forces three sites of one color, one of another and no sites of the third. Rename the singleton color 5 and place it at site 0, the triple color 6, and the remaining cut 7. The two other edited common edges, along different axes outside the square, belong to the triple's sites because the singleton already has four incident edits. These two axes can be 2 and 3. Simultaneous attachment at site 1 or at site 2 would give five incident edits at that site. Up to exchange of 1 with 2 and of the two exterior axes, the attachment sites are $(1,2),(1,3),(3,3)$. The three exterior distinguished edits have axis multiset $557,667,$ or $777$ by parity. Arbitrary positions not touching the four colored sites are allowed.

[light.py](light.py) uses the XOR of the incident-square masks of the edits to count $D$. No graph isometry is applied after the given normalizations. The 25 supports with $D=53$ and 702 with $D=55$ are independently subjected to the same marked-role and propagation kernels used for the five-site test. There are 56,482 deletion masks after the cover test, 133,516 nodes visited, and no remaining masks. This computation allows all physical source spins. It gives no exclusion of all light triples at larger defect counts.

## Commands

    python3 -B replay.py
    python3 -B replay.py --four

The second command runs both small tests described above. It took 3.31 CPU seconds with a maximum recorded per-process peak of 126,044 KiB. No SAT solver or GPU is used. These additional computations are outside Lean.
