# Positive vertical counts at minimum five

Let $G$ be a square-free 683-edge eight-cube graph with 55 even squares, distance 15 to a fully odd graph, and minimum directional crossing count five. On **each** axis attaining that minimum there is a nearest repair with zero edits along that axis. The theorem is independent of the direction profile. It does not exclude the zero-vertical case.

Choose a nearest repair minimizing its vertical count $z$ and suppose $z>0$. Write $S$ for the vertical sites on the projected seven-cube, $R=\partial S$, $t=|E(S)|$, and $A,B$ for the horizontal edge sets, with sizes $n,m$. The crossing syndrome is $A\triangle B\triangle R$. The [strict copying bound](../../phase81/Shore81.lean) gives both horizontal minima at least six. Thus $z\le3$, and either word of length six is itself shortest on the seven-cube, with maximum degree three. Other words have maximum degree four. At a site of $S$ each has degree at most two, since an eight-edge star flip would otherwise shorten the repair or tie its length and lower $z$.

The arithmetic theorem [Arms83.pack](Arms83.lean) works on a common list of slots, with these cardinality bounds, the cut identity $|R|+2t=7z$ and the triangle-free bound $t\le z-1$ for $1\le z\le3$ as inputs. Counting the three-way symmetric difference gives
\[
 k+5+3z=n+t+|B\cap R|,\qquad k=|A\setminus (B\triangle R)|.
\]
Since $|B\cap R|\le2z$, this holds also with the sides reversed, and $n+m+z=15$, one obtains $t=z-1$, $k\le3-z$. On every site the horizontal $B$ degree plus $n$ is at least eight. Three sites form a path, two form a single link. At three sites both words have two boundary edges at each site. At two sites the six-edge side has no edits outside the symmetric difference of the other word with the boundary.

The two horizontal defect counts add to 50 and are even. They differ by at most 30 because the five projected crossing defects change at most six horizontal square parities each. We test every possible split by [minimum-loss seed growth](../../phase81/axis/README.md) on one side and physical subset extension on the other. The primary [join](join.cpp) chooses $n-k$ members of $B\triangle R$ and $k$ arbitrary other edges. No positive-loss or connectivity hypothesis is imposed. A direction with horizontal size $u$ on one side and crossing count $v$ gives a repair of size at most $2u+v$. Cut shortening and exact transformed physical square lists give the final reductions.

| Vertical sites | Placements meeting directional and copying tests | After explicit cuts | Normalized within rows |
|---:|---:|---:|---:|
| 1 | 516,897 | 265,328 | 123,813 |
| 2 | 3,360 | 3,360 | 1,730 |
| 3 | 231 | 231 | 63 |

These rows reduce to 109,428 terminal entries, covering 108,945 distinct parity classes. The [independent check](reverse.cpp) uses the same horizontal seed catalogues and a radial selection on $R$. With $a=|A\cap R|$, $b=|B\cap R|$, $c=|A\cap B\cap R|$, it chooses exactly $(|R|+m+n-5)/2-a-b+c$ common off-boundary edges and then arbitrary outside edges. Its 520,488 candidates are **individually** checked. Of them 268,919 match a terminal parity pattern and the remaining 251,569 shorten on explicit cuts of at most four sites. Comparisons use complete square lists. The [inherited density worker](../../phase80/connected/README.md) with defect count updated to 55 eliminates 12,139,767 roles on 35,181,961 nodes, with no open cases at depth 24. This step uses the universal distance floor 15, empty and transversal floors, and odd-source degree identities. The independent calculation checks geometry and block linkage. It shares the earlier seed generation and does not independently reimplement the density step.

## Replay

On Linux or WSL with Python 3.10+ and GCC C++20, supply a fresh temporary directory.

~~~sh
python3 -B geo.py /tmp/arms83
python3 -B solve.py /tmp/arms83
python3 -B audit.py /tmp/arms83
~~~

The three original steps used 7.64, 227.71 and 14.61 CPU seconds. The density run reported 175,860 KiB peak child RSS. See [geo.json](geo.json), [field.json](field.json) and [audit.json](audit.json). With Core75 compiled, run `lean -j1 Arms83.lean` on Lean 4.19.0. This took 4.80 CPU seconds. The abstract slot theorem uses the usual three axioms. The physical enumerations and final exclusion are native computations.

