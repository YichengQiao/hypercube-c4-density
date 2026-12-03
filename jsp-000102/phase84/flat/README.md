# Minimum seven, no vertical edit, shorter word of length four or five

Take an arbitrary free graph with 683 edges, 55 even squares, minimum incidence seven and a shortest repair of length 15 with no edit along a minimizing axis. The two horizontal words have symmetric difference of size seven and share exactly four edges by Rows82.flat. Their own minima are at least four since a shore repair of length r can be copied using the seven projected defects in a global word of length at most 2r+7. When the smaller word has length five it is either locally shortest or yields a 4+11 representative by copying. Thus in both searches we can bound its degree by three.

Both shore minima are between four and eleven. The [low-defect tests](../../phase81/five/README.md) force at least 16 horizontal defects on each. The total is 48. For n=4 or 5 on the small side, range over its even counts from 16 to 6n. Fix the other side by a joint isometry, using the exact growth method of [phase 81](../../phase81/axis/README.md). Choose every four-subset. For n=5 there is one additional horizontal edge outside the larger word. By [positive loss](../../phase83/pair/README.md) on shortest full repairs this edge shares a horizontal square with the four. Test all such positions modulo permutations of axes completely unused by the larger word. No orientation filter is imposed.

As in [phase 83](../../phase83/six/README.md), reject only explicit shortening cuts, positive-loss violations including upon tied cuts, and violations of incidence or copying bounds. Identify lists of defective squares only by full comparison of physical sets in isometric frames. Reject the terminal words with the [native field tests](../../phase80/connected/README.md) adapted to 55 defects. Cutoffs leave roles undecided. Retry the remaining cases at greater depth and require empty tails.

1,412,912 raw entries map to 1,333,255 terminal words, or 1,326,742 distinct isometry classes by independent recanonicalization. No role remains out of 126,355,883. Of these, 61 required the deeper search. Geometry, elimination and independent audit used 48.35, 2,371.52 and 59.20 CPU seconds. The audit checks the state after generation and the final quotient, not the upstream growth proof.

~~~sh
python3 -B geo.py /tmp/flat84
python3 -B solve.py /tmp/flat84 --two
python3 -B ../audit84.py /tmp/flat84 flat
~~~
