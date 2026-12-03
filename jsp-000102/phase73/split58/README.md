# A prism census and a parity restriction at 5+8

In a square-free eight-cube with one direction of size 88 and seven of size 85, choose a light-axis facet with 51 heavy edges. Suppose an ordinary axis $j$ splits its 13 missing heavy sites into sets of five and eight. If $j$ has at most 37 edges on this facet, it has exactly 37, the six ordinary counts sum to 246, **all six are odd**, and the five ordinary counts on the five-hole side are $(19,19,21,21,21)$ up to order. The all-odd branch is open in this computation.

## Complete auxiliary census

Take two square-free five-cube sheets joined at 27 of the 32 addresses. We classify every square-free such prism attaining 101 horizontal edges. For each of the seven possible hole sets up to isometry, [words.py](words.py) uses the physical square and total-count formula. Its extra variables witness a double selection on the eligible slots. A blocker forces the next assignment to exceed a saved word in some slot. By the upper bound 101, domination at the required count means equality. The seven negative terminals pass C DRAT checking. The regenerated DRATs have 193,183 bytes in total. All input physical graphs are checked.

An independent [search](blind.cpp) dispenses with both the capacity input and the SAT encoding. It covers all 201,376 sets of five holes by taking all signed permutations of each previously unseen set. The seven known orientations are tried first for direct comparison. The initial capacity of a slot is one, or two if it touches a hole. On any square whose four slots sum to more than six, some slot must lose capacity. Try every such decrement, stopping when fewer than 101 copies remain. If the square test passes, try sheet colorings and all remaining decrements in nondecreasing slot order. On each square without a zero, the single slots must include both colors. Propagate forced colors and branch on the remaining ones. Every feasible graph is reachable, since at every overfull square at least one still-excessive slot can be lowered. There are 131 mask orbits and 1,083 coloring calls including repeats. The 202 distinct feasible words on the seven masks all have weight 101. Both methods produce exactly the same set.

The coloring census uses the [phase-72 binary component algorithm](../../phase72/colors/count.cpp). Every one of its 80,880 assignments modulo sheet exchange is converted to a physical six-cube and tested on every square. The [independent orbit labelling](../../phase72/mixed/audit.cpp) identifies actual signed-permutation classes. The designated column is unique at 27, so every isometry between these words preserves the designated column. If the hole stabilizer has size $u$ in the five-cube, a normalized graph with stabilizer $v$ must occur $u/v$ times after sheet exchange. The checker verifies this equality for each orbit. With the designated coordinate fixed there are 166,295,040 labelled graphs, in 21,661 classes.

| Five ordinary counts | Low prism classes | Compatible high placements per class |
|---|---:|---:|
| 19 19 21 21 21 | 13,625 | 282,240 |
| 19 20 20 21 21 | 6,815 | 94,080 |
| 20 20 20 20 21 | 1,221 | 0 |

[cards.json.gz](cards.json.gz) records six 32-bit direction words, normalized multiplicity and stabilizer order per physical representative. Each slot address deletes the direction bit from the endpoint. The first five words encode the two horizontal sheets and the last encodes the designated sites.

## Application to the eight-cube

The opposite facet has at most 264 ordinary edges and the near one therefore has at least 246. The [prism bounds](../../phase69/quarter/) on the two five-column sums give at most $101+108=209$. The 37-column and both prisms must attain these limits. The eight-hole prism has $24+108=132$ edges. Its five counts are all even and at least 20 by the [dense atlas](../../phase64/census/). Consequently 37 is the unique minimum near count.

In the far sheets, both of size 132, the two counts along $j$ sum to 48. The atlas permits only $24+24$ or $23+25$. At 24 both sheets have only even counts. At 25 every count is odd. A sheet with a 23 has either all odd counts or exactly two even counts. The complement relative to 85 thus has zero or two even columns. This rules out the last row of the table.

For the two-even case, place a low prism in one of its 6,815 normalized orientations. Keep all labelled high prisms with compatible quotas. The [nine near spectra](../near246/screen.json) of minimum 37 agree exactly with the preliminary list from the [paired column counts](../near246/scan13.py). The tree groups low prisms by their hole sites and ordered counts. In a group, intersect the actual edge sets. A matching larger than 27 in the common graph of these edges and a particular high prism rules out 37 joins for **every** low prism in the group. Otherwise split the group by presence of a physical edge, retaining both branches. Test exact matching at singletons. This reduces 641,155,200 compatible labelled pairs to 42,952,558 matching calls, leaving 331,816 possible prism pairs.

For each pair retain only $j$ links forced by an exposed-site argument from the [4+9 check](../z37/README.md). There are 8,514 pairs with slack where no links have to be fixed. Every legal assignment contains its row's fixed edges. The two [far pairing checks](../near246/README.md) agree row by row. Of 966,771 pairs allowed by the ordinary matching sum, 112 pass the far heavy matching bound. All violate the joint bound of 70 disjoint omissions. The tree, near links and incoming atlases are shared by these two checks.

[Mixed73.oddIf37](Mixed73.lean) connects the resulting external packing input to actual edges. Its only problem-specific assumptions besides the physical hypotheses are Quarter69.UpperInputs and Mixed73.packingInput. The census, tree and packing enumeration are outside Lean. Reported axioms are propext, Classical.choice, Lean.ofReduceBool and Quot.sound.

## Reproduction and open work

With Python 3.11+, python-sat 1.9.dev25 and GCC/G++ on Linux, run

~~~sh
python3 -B replay.py
python3 -B replay.py --full --ptx /directory/with/pass-and-other-ptx
lean -j1 Mixed73.lean
~~~

The first command redoes the entire auxiliary prism census. The second adds the complete tree and both far pairing tests, using the [phase-72 GPU setup](../../phase72/bulk/README.md). Without the PTX option full replay uses CPU filtering. The Lean command requires the compiled imports of Columns73. The [clean full run](cold.txt) took 53.84 CPU seconds, 77.99 elapsed seconds and 336,444 KiB peak host process memory. Peak GPU memory was not measured.

The all-odd class has 3,845,520,000 compatible prism pairs. A deterministic, evenly spaced sample of 20 low representatives produced 26,334 pairs admitting 37 joins. Multiplication by $13625/20$ suggests about 17.9 million pairs. This is an estimate without a confidence bound. In the two-even branch the analogous 20-representative extrapolation was about 197,000 compared with the actual 331,816. Add the option `--pilot` to reproduce [the sampling calculation](pilot.json). A full all-odd test would need more resources or a further reduction.
