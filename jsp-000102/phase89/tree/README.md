# Minimum incidence eleven with four vertical edits

Assume a free graph of size 683 has 57 even squares. Choose an axis attaining the least incidence 11 and a nearest all-odd repair minimizing the number $z$ of edits on that axis. The repair length is 15 by [phase 86](../../phase86). Here we exclude $z=4$.

Write $Z$ for the four sites in the projected seven-cube, $t$ for the number of links induced by them, $R=\partial Z$, and $A,B$ for the two horizontal lists. The crossing defects are $P=R\triangle A\triangle B$, of size 11. Since $|A|+|B|=11$, we have $28-2t\le22$. By bipartiteness $t\le4$. At a site each list has horizontal degree at most two. A larger degree would permit toggling the eight incident edges at a vertex and shortening the word or decreasing $z$ without changing the length. Both lists have size at least three by strict copying. Throughout, a square with $k$ edits contributes $\lfloor k/2\rfloor$ cancellations. The two facets require exactly $(66-46)/2=10$ cancellations.

## Four links

Then $Z$ is a square. Call its two coordinate directions internal. Outside $Z$ the cut consists of 20 arms, each changing an external coordinate. If $A,B$ were disjoint subsets of the cut, $|P|$ would be 9. At each slot the excess over this simple subtraction is two for a doubled cut slot or a non-cut slot used on either or both sides. Thus there is just one such slot. Let $w$ count the non-cut edits in the two lists, so $w\le2$ and all these edits project to the same slot.

Pairs of arms in a horizontal square are either rooted at the same site on the same side, or in an internal direction square with parallel arms. There can be at most $c=\lfloor(11-w)/2\rfloor$ pairs of the first kind. An internal axis with no horizontal edit contributes 11 to the horizontal incidence before cancellations and zero to the crossing incidence. It therefore permits no cancellations.

If the non-cut edit is external, neither internal axis can contribute a cancellation. A square on external axes containing the non-cut edit and an arm preserves both internal bits. This fixes a unique possible root of the arm. At most two arms per side use that root, giving at most $2w$ further cancellations. With no non-cut edit this same bound holds. If the non-cut edit is internal, all further cancellations use its axis. Horizontal raw incidence there is $11+5w$ and crossing incidence $w\bmod 2$. Hence at most $\lfloor(5w+(w\bmod 2))/2\rfloor$ cancellations use the axis. Both bounds fall short of ten. `Least89.square` checks this last arithmetic.

## Three links

An induced four-site graph with three links in a cube is a path or a star. Its three directions are distinct. In a path, repeating the first direction at step three would close the square. Thus translation and permutation send $Z$ to one of the two configurations in [tree.cpp](tree.cpp). Triangle equality makes $A,B$ disjoint subsets of the 22-arm cut. We interchange the two layers to take $3\le |A|\le5$. The recorded run disables the optional ordering of the four unused axes. It enumerates all $B$ and all eligible submasks of the complement. Only the site degree limit, ten cancellations and the incidence floor eleven are imposed. On axis $j$, a list of size $n$ contributes $n+5k_j-2c_j$ horizontally, where $k_j$ is its axis count and $c_j$ counts cancellations involving the axis. Each selected arm subtracts one from the corresponding crossing count. This gives the exact balance used here.

There are 66,876 star words and 70,092 path words. The inherited role and field test rejects all 6,618,624 filtered roles without a longer retry. The run with an existing worker used 35.31 CPU seconds. The full native search is outside Lean.

~~~sh
python3 -B run.py "$(mktemp -d)"
~~~
