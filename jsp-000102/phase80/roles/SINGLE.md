# A unique horizontal cost of ten

For every square-free graph of 683 edges in the eight-cube, the horizontal cost multiset cannot be **one 10 and seven 11s**. This conclusion uses the [zero-column and varying-bit exclusion](../mixed/TEN.md). We derive the restrictions on three-site pivots below, including a second five-site exclusion. The geometry is a paper proof, and the numerical exclusion is a native computation.

## The common full source

Denote the cost-ten axis by $i$ and choose fixed minimizing horizontal repairs $R_a$. Use the pivots and gauged full extensions $H_a$ of [SUM](SUM.md), writing $T_{ab}$ for the number of edits in $R_a$ along $b$. All full extensions of $R_i$ from different triples coincide. Indeed their discrepancies live in column $i$ and are constant there by square parity. Each has fewer than 64 edits there (at most eleven from a partner and six from a pivot), so any two differ at fewer than 128 positions. Write $W$ for the edits of this fixed $H_i$ and $X$ for its ten horizontal edits.

All seven $T_{ij}$ are positive by the zero-column exclusion. In fact a zero count implies that $R_i$ has common column parity matching the original column $j$. This is also the repaired parity of $R_j$, by summing the other seven counts with eleven edits. Hence the pivot size in that case is automatically even. At least four of the seven counts are one. Call those columns singletons.

## Sizes and variation for a triple of total 32

We recall some details needed to specify the roles of the external computation. Apply all three inequalities in SUM with 32 replacing 31. In particular
$$ E_5\ge s-2,\qquad E_5+E_8\ge5s-17.$$
Distinguished-bit variation then requires at most five sites. Indeed $s>8$ fails the first edge-count bound $32\ge7s-2E(s)$. For proper splits at sizes 6, 7 and 8 the common-link maxima are respectively 5, 7 and 9, insufficient with $E_8\le7,9,12$.

At size five with variation, $E_5=3$ forces $E_8=5$ and equality against the base and against the four-gauge mean. On all distinguished axes the prescribed nonowner spokes are edited, owner spokes unedited, and every distinguished internal link is edited with differently colored endpoints neither of which owns its axis. These are the minimizing states of the single-base comparison. No exterior distinguished edit is possible. Thus after each color flip the number of edits on its own column is five minus the number of internal links there. The only allowed numbers are 5,4,4 since all four full distances are 15. The two distinguished links would therefore have to run on different axes, one occurrence each. But a connected square with a pendant is the only five-site graph with five links, and has only one axis with a single link.

If $E_5=4$, the variation splits the sites into a common square and a singleton. $E_8=4$ would again force base equality and five own-column edits everywhere, impossible for the two costs of eleven by parity of full distances. If $E_8=5$ there is at most one excess unit against the base price. There is just one distinguished link, the pendant. The nominal own-column edit count on either other distinguished axis is five. Restoring even counts on the two axes of cost eleven forces the pendant along one of them and a deviation on the other. In particular the pendant is itself at the minimizing price. We will use the varying-bit exclusion of TEN when this deviation must remove a nonowner spoke. For smaller $s=3,4$ with variation we have $E_5\le s-2$, forcing equality for the four-gauge mean, so every full distance is 15. At this mean price the distinguished internal links must again be edited with two different nonowner colors, and all exterior spokes at colored sites are edited precisely for nonowners. Edits on distinguished edges away from the sites remain possible.

For any $j$ the pivot $P_{ij}$ has size at most four. Six sites would require discrepancy at least 22. Five would require at least five internal common links since the discrepancy is even and at most 21. Choosing as third axis a square direction of this five-site shape gives a varying triple union of size at least five with at least two sites in each of two levels. This contradicts the previous classification.

## Restricting singleton pivots

For singleton $j$, let $P_j=P_{ij}$. Its size is odd by the column parity computation and at least three by $15\le11+1+|P_j|$. Thus $|P_j|=3$. The extension of $R_j$ must use all three distinct $j$-edges of the pivot, avoiding its singleton edit. Hence neither endpoint of that edit is in $P_j$, no internal link runs along $j$, and $H_j$ has size of edit set 15.

Put $e_j$ equal to the number of links of $P_j$ other than along $i,j$. Toggling this six-direction boundary in the nine edits of $X$ outside $j$ leaves $11-T_{ji}$ edits. Since $T_{ji}\ge2$, at least $9-e_j$ of the nine lie on that boundary. Thus at most $e_j$ are missed.

Each such internal link, along a direction $k$, forces at least one missed edit on $k$ entirely disjoint from $P_j$. Indeed use the triple $i,j,k$ with variation along $k$. In the size-five case, there would be two sites of color $k$ outside $P_j$. Each would nominally contribute one $j$ edit surviving in $R_i$. Since $T_{ij}=1$, the unique deviation must remove one such spoke. This is exactly the omitted-spoke case in TEN. In sizes three and four the mean price is attained. The extension of $R_k$ has four edits on $k$. Of these exactly $s-\rho_k$ touch a colored site, where $\rho_k\ge1$ is the internal link count in that direction. Hence at least one is disjoint from the sites, and remains an edit of $R_i$.

The links of a three-site set run on distinct axes. The miss bound is therefore attained exactly. There is no internal edit in $X$ on such a set. The boundary comparison above is tight and $T_{ji}=2$. Now $H_i$ must have exactly five $i$-edits, three at the distinct pivot sites and two elsewhere. Thus $|W|=15$, no internal link of $P_j$ runs along $i$, there is no internal $W$-edit, and switching $P_j$ preserves full optimality.

## Intersections

For two singleton columns $j,k$, their pivots cannot coincide. The $k$ singleton avoids its own pivot and would be missed at $P_j$, but no internal $k$ link exists there. The pivots cannot be disjoint either. Then $P_{jk}$ would have size six and require at least seven links on axes other than $j,k$ to have discrepancy at most 22. With at most seven links in total, there could be none along $k$. This discrepancy would use the full 22, forcing $T_{jk}=0$. Yet switching the three $k$-edges from $P_j$ against one edit requires at least two edits.

Suppose their intersection has size one. The triple then has five sites, colored with multiplicities $1,2,2$ for $i,j,k$. Variation along $j$ or $k$ is excluded by the same omitted-spoke argument, since a distinguished pendant along one must have both ends in the pivot of the other. Variation along $i$ is already excluded by parity. Without variation $E_5=E_8\ge4$. Four links would force base equality and five own-column edits everywhere, again impossible. At five links the base has at most two excess units. Its nominal nonowner spokes would give two edits on $j$ from sites of color $k$ in $R_i$, and two edits on $k$ from color $j$. Thus both excess units must be used on omitting one spoke of each kind. All other base prices are attained and the base has distance 15. Its common internal edits are exactly the differently colored links, and every edit touches the sites. All three color flips also have distance 15.

[overlap.py](overlap.py) enumerates the square with a common pendant, all colorings of the indicated multiplicities up to exchanging $j,k$, both choices for each omitted spoke, and all remaining common boundary edits giving half-occupation on the cut of each color. The generated list after imposing $D\ge53$ consists of 5,904 rows. As in SUM, apply the physical kernels with no column parity restriction. After the four-cover test 158,008 assignments remain. None survives 758,708 nodes. The 1,296-row optional subset obtained by imposing the parities of profile A or B and shortestness is unnecessary.

## A family of triples

Thus the singleton pivots are distinct triples intersecting pairwise in exactly two sites. They either share a fixed pair of sites or fit in four sites. Indeed start with two triples $abc,abd$. Any third either contains $ab$ or is $acd,bcd$. In the latter case every triple must lie in $abcd$.

For a vertex subset $V$ define its half cost
$$f(V)=|\partial V|/2-|W\cap\partial V|.$$
This is nonnegative by shortestness, and zero for each pivot. For any two pivots $A,B$ we have
$$ 0=f(A)+f(B)=f(A\cup B)+f(A\cap B)+\sigma,$$
where $\sigma=1$ if their two distinct sites are adjacent by an unedited edge, $-1$ if by an edited edge, and zero otherwise. This follows by counting cut edges.

If the family fits in four sites it contains all four triples. No pair of these sites can be linked by an edit since it lies together in a pivot. Nor can they be linked by an unedited edge, by the displayed identity applied to the two triples omitting them separately. Every site therefore has three incident horizontal edits (each pivot cuts nine of them), with no double counting, impossible for ten edits.

Otherwise let the shared core be two sites and let the remaining sites be the distinct leaves. A singleton edge never meets the core, as it avoids its own pivot. Each pivot hits at least $m-1-e_j$ other singleton edges, where $m$ is their number. These edges all touch its leaf. At most $m-1$ singleton edges can join two leaves since their directions are distinct and they form a forest. The total number of leaf incidences is thus at most $2m-1$. For $m\ge5$ this contradicts $m(m-3)\le2m-1$.

For $m=4$ at least one pair of the six sites must share a physical $i$-edge, since there are only five such edits. Both ends must be leaves. Write $a$ for the number of links between the two core sites (zero or one), and $b_j$ for the number of core neighbors of leaf $j$. A core link cannot have a singleton direction, as it belongs to every pivot. Therefore each leaf has at least $3-b_j$ singleton incidences, by the exact miss rule. The incidence bound of seven gives $\sum b_j\ge5$. Thus some leaf has two core neighbors, putting the core sites at distance two. All sites adjacent to either core site have the same parity. At least one of the two leaves on a common $i$-edge consequently has no core neighbor. Since the core sites have only two common neighbors, the remaining three leaves provide at most $2+2+1$ links. Equality is necessary. It requires three internal singleton edges among the four leaves. Each must touch the unique leaf with no core neighbor, but that leaf is already adjacent along $i$ to one of the three others. This leaves at most two possible singleton edges, a contradiction.

## Replay

Run `python3 -B sum.py --overlap` under Linux or WSL, using the same dependencies as SUM. The run in [overlap.json](overlap.json) took 4.515 CPU seconds and peaked at 126,068 KiB. The proof of the set-family contradiction is independent of the details of both five-site programs. It uses their exclusion statements, earlier finite bounds, and the indicated paper deductions. No Lean binding for the complete theorem is claimed.
