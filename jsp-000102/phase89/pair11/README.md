# Two vertical edits at minimum incidence eleven

Use [the three-site notation and coverage](../prongs/), with $z=2$, $n+m=13$ and $3\le n\le6$. With $t$ the adjacency indicator of the two sites, the exterior count is $k=n-8+t+h\le n-3$. Both seeded degrees are at least $5-n$. They cannot both vanish since $t+h\ge8-n\ge2$. A single zero therefore requires $n\ge5$, and the other degree plus $t$ must be at least $8-n$. The extra visitor checks precisely this bound. We check the empty five- and six-edit low-weight banks at launch.

For $n=5,6$, [limits.py](limits.py) enumerates every subset of the two, eighteen and three small layer shapes at respective length and cancellation count $(5,7),(6,8),(6,9)$. The least cancellation for each prefix length is a lower bound for any order of placing such a layer. We use one further restriction for $n=6$ requiring at least eight horizontal cancellations. Suppose a zero site is more than two steps from the other site, and neither it nor any neighbour touches a seeded edge. Then $t=0$ and $k=0$. For positive loss, the vertical edit there needs at least one radial edit of the small layer. There are at most two. They share no horizontal square with any other eligible edit except each other. One leaves at most seven cancellations on the residual five slots. Two leave at most six on four slots, plus one on the radial pair. Neither can reach eight.

We retained **1,593,433** representative charts and rejected 2,555,054 roles, with no deeper retry. The recorded stages took 768.90 CPU seconds with some seed banks already cached. Fresh commands below regenerate those banks using the same generator. Two preliminary unaccelerated attempts stopped at wall limits of 160 and 190 seconds. The eight completed six-edit literal batches were unchanged in the accelerated run. The independent checker tests every literal and 93,253 additional sample outputs by physical square keys. Of these combined checks, 30 use explicit switches. The independent placement sample permits at most two exterior edits. One sample initially gave 151 versus 118 lines because exterior choice order can repeat. We now compare full sets of sorted physical words before isometry reduction in every sampled batch. Only this comparison supplies the placement check. We do not claim an independent exhaustive re-enumeration of all inputs.

~~~sh
t=$(mktemp -d)
python3 -B geo.py "$t" 2 3
python3 -B geo.py "$t" 2 4 --reuse
python3 -B fast.py "$t" 5
python3 -B fast.py "$t" 6 --reuse
for k in solve density audit; do python3 -B "$k.py" "$t" large || exit 1; done
python3 -B check.py
~~~
