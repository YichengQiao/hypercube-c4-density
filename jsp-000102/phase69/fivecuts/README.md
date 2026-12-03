# At most three light axes can have a twelve-hole side

In a square-free eight-cube graph with directional counts 88 and seven 85s, call each of the 40 missing edges of the 88-edge direction a hole. A side of an ordinary direction fixes the corresponding bit of the seven-bit hole address. At most three ordinary directions can have a side containing exactly twelve holes.

## Four-axis proof

Suppose four distinct axes have such sides. Use a 1 for the chosen side, independently on each axis. Each of the 16 patterns has at most eight holes. Every pair of chosen sides has four or five holes in common by [Paper69.twoTwelves](../quadrants/Paper69.lean).

Project onto any three of the axes. In a cell with $n$ holes, there are $16-n$ heavy edges. The number of ordinary edges in the other four directions is at most

$$D(n)=\min(32+4n,\;40+n-(n\bmod 2),\;48).$$

Indeed, each slot can be occupied in both heavy layers only when one endpoint is a hole. There are 32 slots and each hole has four incidences. The total edge ceiling is 56, and every 56-edge five-cube has only even direction counts. An odd $n$ lowers this ceiling by one. The two four-cube layers have at most 24 edges each. See the [five-cube direction scan](../../phase68/joint/catalogues.json). The eight cells partition the edges in the other four ordinary directions, so the sum of their capacities must be at least $4\cdot85=340$.

Let $u,v,w$ count the three pairwise intersections in axis order $AB,AC,BC$, and let $t$ count the triple intersection. The counts in binary order, with $A$ the low bit, are

$$ (4+u+v+w-t,\,12-u-v+t,\,12-u-w+t,\,u-t,\,12-v-w+t,\,v-t,\,w-t,\,t). $$

Check the two choices 4 and 5 for each of $u,v,w$ and $0\le t\le\min(u,v,w)$. The cell sizes must be at most 16. There are 19 ordered profiles with total capacity at least 340. In all of them the all-zero cell has at least 14 holes.

Return to the four-axis counts. If $z$ counts the zero cell and $a_i$ counts only bit $i$ set, dropping that bit gives $z+a_i\ge14$. Hence $z+\sum_i a_i\ge56-3z\ge32$. The other eleven cells share at most eight holes. Within any cell, the remaining three ordinary directions have capacity at most $\min(18,12+3n)$, by the two three-cube ceilings of nine and the slot argument. Even allowing the first five cells their full capacity, the total is at most $5\cdot18+11\cdot12+3\cdot8=246$. It would have to be $3\cdot85=255$.

## Separate five-axis bound

With only a lower bound of four on each pairwise intersection and no capacity information, five such sides are impossible. Each of the 32 patterns has at most four holes. Let $n_i$ count holes with $i$ chosen bits and let $P$ be the sum of the ten pair counts. The five marginals sum to 60. Counting by weight gives

$$ P+5\cdot40+n_3+n_4=3\cdot60+5n_0+2n_1. $$

Here $P\ge40$, $n_0\le4$, and $n_1\le20$. Equality forces $n_0=4$, $n_1=20$, and $n_3=n_4=0$. The 16 remaining holes at weights 2 and 5 would require $3n_5=8$.

## Scope and reproduction

[FourCuts69.noFour](FourCuts69.lean) starts from 128 hole bits in product coordinates, derives the eight-per-cell limit, and rules out the four marginal counts, six pair bounds and five aggregate capacity inequalities together. Its frequency version is FourCuts69.impossible. [Five69.impossible](Five69.lean) uses all 32 multiplicities, five bit counts and ten pair constraints. Both use kernel reduction for the finite tables. The extraction of these input inequalities and the coordinate chart from the full eight-cube graph are the paper arguments above. Neither standalone module imports the earlier graph modules, classifies the 56-edge graphs, or supplies an unrestricted eight-cube upper bound.

~~~sh
python3 -B replay.py
python3 -B replay.py --lean /absolute/path/to/lean
~~~

The Python check compares the explicit linear expressions in the Lean source with the corresponding binary labels. It independently enumerates the triple profiles from the four heaviest cells and checks the five-axis weight relaxation. The optional Lean 4.19.0 check starts with just the two source files in an empty temporary directory. The [receipt](receipt.json) contains all 19 profiles, hashes, compiler version and printed axioms. The two Lean compilations took 4.719 CPU seconds and 4.693 seconds elapsed. The only axioms used are propext, Quot.sound and, in the four-axis combination, Classical.choice. These standalone modules have their own receipt independently of the main module list.
