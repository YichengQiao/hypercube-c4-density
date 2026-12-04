# Minimum incidence eleven with three vertical edits

Take the same graph, chosen direction and preferred repair as in [the four-site proof](../tree/). Use the [two-list notation](../../phase84/v9/README.md), now with $z=3$, $3\le n\le m$ and $n+m=12$. The horizontal defect weights are even and sum to 46. Strict copying gives both facet minima at least three, hence defect weight at least 12 by the prior [facet estimates](../../phase83/top/ELEVEN.md). Equivalently for the smaller list the bottom weights can be checked by the same radius and collision bounds used in the prior enumeration. In a size tie seed the side of smaller defect weight.

Write $R$ for the boundary of the three vertical sites, $t$ for their internal links, $h=|B\cap R|$, $L=B\triangle R$. The crossing count is $|A\triangle L|=11$. Therefore
$$
 |A\setminus L|=n-11+t+h,\qquad |L|=11+n-2|A\setminus L|.
$$
Every site has degree at most two in each horizontal list. Thus $t\le2$, $h\le6$ and there are at most three exterior edits. Each site has degree at least $5-n$ in $B$. Indeed its two partners contribute at most four to $h$. Two degree-zero sites would imply $h+t\le4$, short of the minimum $11-n\ge5$. In the additional visitor for a single zero site, the two positive degrees sum to at least $9-n$, and together with $t$ to at least $11-n$. All possible third sites meeting these necessary bounds are tried.

Generate all choices inside $L$ and complete them by the [loss bound](../../phase84/one9/README.md). The switched total on the crossing square of an exterior edit is odd. Its mandatory positive loss must come from a horizontal square. Thus $r$ still needed exterior edits require at least $r/2$ further cancellations. Some edit contributes at least the average after deducting at most one interaction for each pair. These facts justify the early tests even with three edits still needed. The size-five layers of weights 12 and 14 are empty as checked directly at launch. The list generator uses an upper degree of four and forbids adjacent degree-four sites across an unselected edit, since switching both sites would shorten the repair.

The native pass produced 55,198 literals, of which 49,783 survived the second quotient. All 752,846 field roles failed. The independent physical keys cover all literals and 451 outputs of stratified alternative placement samples. The size-six group has no alternative sample. The active recorded stages total 304.63 CPU seconds. An earlier size-five attempt with no empty-layer precheck timed out at 180 seconds. It gave no exclusion. Kernel code `Least89.remaining` takes the completed physical test as a premise.

~~~sh
t=$(mktemp -d)
python3 -B geo.py "$t" 3 6
for n in 3 4 5; do python3 -B geo.py "$t" 3 "$n" --reuse || exit 1; done
for k in solve density audit; do python3 -B "$k.py" "$t" large || exit 1; done
python3 -B check.py
~~~
