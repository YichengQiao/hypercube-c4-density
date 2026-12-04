# Why five deletions alone cannot make both shores odd

Let G be a square-free eight-cube graph of at least 683 edges.
Suppose deleting five horizontal edges M makes the two shores
of some cut odd. Call the resulting graph R, and retain the
crossing bits T. Use the [fold and degree
prices](../../phase91/paper.tex) and put q(d)=(d−5)(d−6)/2,
Q the total charge in R, Q' the total in its fold, and Y the
number of deletions joining two T sites. The prices imply

    Q + Q' = 4 + 6p,    Q + p + 2Y ≤ 18,    15 + Q_G ≤ Q + Y.

Q+p is even by the fold identity. Thus the possibilities
(Q,Y,p) are (16,0,2), (14,1,2), (15,0,3). All have Q_G=0
except the first, which allows Q_G≤1 and has Q'=0.

## The tournament at a vertex

Write h for the horizontal R degree at x, n=7−h for its number
of missing horizontal arms and m for its deletion degree.
Sum the horizontal R degrees of the n neighbors reached on
missing arms, obtaining B. Let w count unjoined sites among
those n neighbors, and L be their total deletion degree.

    4n+w ≤ B+L+Q_G,     L≤5,     B+hm ≤ choose(n,2)+nh.

The first bound uses d+q(d)≥5 at each neighbor. Each deletion
meets at most one neighbor since the neighbors have the same
vertex parity. For the last bound, an unordered pair of missing
arms gives exactly one selected opposite arm by oddness.
This orients a tournament on the missing arms. Each neighbor
can contribute at most h more incidences, except for the m
neighbors reached on deletions. Such an incidence would make
a three-edge path in R by oddness and a full square in G.

If d_R(x)≤2 and Q_G=0 then h≤2 and m≥3. The three possible
values of h contradict the displayed bounds. If Q_G=1 then
m≥2, Y=Q'=0. When x is joined, h≤1 and w≥m. Otherwise its
folded degree is at most h+w, so w≥5−h. Again the bounds
contradict all cases. Thus every repaired degree is at least three.

## Nonleaves and equality

Pointwise, q(d_R)≤m+1[m≥2]+2q(d_G), checked for 3≤d_R≤d_G≤7.
The deletion graph is a forest because it is bipartite, has
only five edges and has no four-cycle. Thus it has at most four
nonleaves, with equality only on a five-edge path. Summing
gives Q≤14+2Q_G. This excludes Q=15. At Q=16, equality
requires the path and the unique original charge on that path
(an untouched vertex would pay at most one). This concentrates
16 units in one shore, exceeding its sector budget of 14.

At Q=14 all four internal vertices of the deletion path
originally have degree five. At any such x we have m=2
and d_R=3. If joined then h=2 and w≥1 since Y=1.
If unjoined then h=3 and w≥1 since Q'≤2 forces folded
degree at least four. Either way the tournament gives L≥5.
Thus all three opposite-parity path vertices neighbor x.
Two same-parity internal vertices consequently have three
common neighbors. Distinct cube vertices have at most two.
This proves the claim without a search or a catalogue.

## Formal components

`Tournament92.bound` and `Tournament92.lower` prove the
physical tournament bounds. `Tournament92.five` and
`Tournament92.fiveOne` give the minimum repaired degree.
`Square92.three` excludes three common neighbors.
`Square92.no` gives an alternative obstruction for three
deletions on a square. See the parent-directory modules for
the scalar, path and global composition. These two modules
import Find91, Geometry76 and Matching91 with their ordinary
dependencies. With these dependencies compiled and the cache
on LEAN_PATH, run

    lean -j1 Tournament92.lean
    lean -j1 Square92.lean

Lean 4.19.0 reports only propext, Quot.sound and, in the
tournament lower bound and its consequences, Classical.choice.
No native evaluation is required. The exploratory forest
enumerator is unnecessary for the result.
