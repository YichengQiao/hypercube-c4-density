# Full vertices in the six-cube and missing three-stars in the eight-cube

**The six-cube theorem.** Among square-free subgraphs of the six-cube having degree six at a prescribed vertex, the maximum is **130 edges**. Consequently every coordinate six-face of any square-free eight-cube graph that contains a vertex of global degree eight has at most 130 edges. This applies on either parity side and to every directional profile.

The known six-cube edge maximum is 132. At 131 and 132 edges the earlier complete cube-isometry catalogues contain respectively 12,114 and 122 representatives. Scanning the six incident physical edges at all 64 vertices of every representative gives maximum degree five in every case. Full degree is invariant under a cube isometry. An actual 130-edge graph has full degree at vertex 16. Translation puts it at any prescribed vertex. Its edge table is in the control field of [center.json](center.json). The independent edge-list check enumerates all 240 coordinate squares. The upper bound is a corollary of the existing census. [Census source and coverage](../../phase64/census/six.cpp) · [Independent six-cube checks](../../phase64/censuscheck/README.md)

**Three full vertices at distances 4,4,6.** For a square-free 683-edge eight-cube graph of profile A, the earlier reduction for this geometry left 307 orbits of signed six-face loss arrays under the root symmetries. The present tests exclude 141. At most **166** loss-array orbits and **9,372** integral fillings on their chosen representatives survive. A filling specifies only the numbers of marked degree-six vertices with each missing pair of directions and pair of address bits. It carries no assertion of graph realizability. All ten previous half-axis marginal types still occur. The other three-root geometry 4,4,4 lies outside this count. [Prior reduction, normalization and scope](../../phase66/global/FRONT446.md) · [Counts by marginal](sym.json) · [Surviving arrays and fillings](sym.json.gz)

## From a physical graph to the finite tests

Normalize the three vertices on the marked shore to 0, 15, 113. Their unique shared varying coordinate is the heavy axis, with 88 edges. The other seven axes each have 85 edges. On this shore the degree histogram is 91 vertices of degree five, 34 of degree six, and the three prescribed vertices of degree eight. There are sixteen signed normals \(u=(i,b)\). A pair of such normals with different axes specifies one of 112 physical six-faces \(F\). Let \(k_F\) count prescribed vertices in \(F\), \(r_F\) be its integral loss, \(X_F\) count degree-six vertices of \(F\) missing precisely the two normal directions in the global graph, and \(m_u\) count all degree-six vertices at that signed coordinate missing its axis. Write \(c_F\) for the local degree-six count on the marked shore and \(S_F\) for the sum of \(\binom{d_F(v)}3\) there. The upstream six-face inequality and congruence give
\[
 c_F=k_F+X_F,\qquad S_F=158+c_F-3\lceil k_F/2\rceil-3r_F,\qquad
 0\le X_F\le(k_F\bmod2)+2r_F,\qquad \sum_{F\ni u}X_F=m_u .
\]
In the marginal notation \(F\ni u\) means that \(u\) is one of the two specifications of \(F\). There are seven loss units in total. These statements and the completeness of the 307 starting orbits are inputs. [Signed-face proof](../../phase66/global/README.md) · [Degree histogram](../../phase63/global/README.md)

The equality of the two orientations of each pair is imposed from the beginning. Select an unprocessed signed normal and assign its remaining multiplicity among the remaining neighbors in every way within the caps and their remaining demands. Remove this normal and recurse. A fixed admissible array follows exactly one branch because the next normal is chosen deterministically from the residual state. Each recorded array is checked for distinctness, both-end marginals and every cap. No branch reached the diagnostic cap of 10,000 solutions on any row. This gives 18,942 integral fillings.

For each six-face enumerate local degree histograms with support in degrees 3 through 6, the specified \(S_F,c_F\), and edge count at most 132. The degree-six vertices on this shore have mutual distance at least four. Five such words in six bits would have total mutual distance at least 40. Each bit contributes at most six, bounding this total by 36, so \(c_F\le4\). At 131 or 132 edges use the physical histograms of the earlier complete tables. Sum local edge ranges on coordinate partitions and on each seven-facet. This retains 18,798 fillings on 304 loss arrays. [Enumeration](exact.py) · [Local histograms](support.py)

A three-face contains at most one marked-shore three-star (three selected edges incident with the same vertex). Two centers on this shore would be at distance two, and their common square would be full. Each star is counted once at its center. Hence exactly \(1792-(91\binom53+34\binom63+3\binom83)=34\) of the three-faces lack such a star. None contains any of the three full vertices. This leaves 1,624 physical addresses in which the 34 distinct absent stars can occur. For any six-face,
\[
 h_F=160-S_F=2-k_F-X_F+3\lceil k_F/2\rceil+3r_F
\]
is the number of these missing stars inside it. Each physical three-face lies in the ten six-faces obtained by choosing two of its five signed fixed axes.

For any integer price \(y_F\), the sum \(\sum_F y_F h_F\) is at most the sum of the 34 largest prices of the 1,624 candidate three-faces, where a three-face is priced by summing its ten entries. This remains valid for negative prices. For a second test assign each signed normal an integer weight \(a_u\). For each of the 34 absent stars let \(w\) be the sum of the five weights on its fixed signed normals. The number \(d_u\) of absent stars fixed at \(u\) equals \(\sum_{F\ni u}h_F/4\). Thus
\[
 T=\sum w=\sum_u a_ud_u,\qquad
 U=\sum w^2=\sum_u a_u^2 d_u+2\sum_{F=(u,v)}a_ua_vh_F .
\]
If \(t=T\bmod34\) in \(0,\ldots,33\), then \(34U-T^2\ge t(34-t)\). Indeed, 34 integers at fixed total have least sum of squares when any two differ by at most one. Equivalently sum the integer products \((w-\lfloor T/34\rfloor)(w-\lfloor T/34\rfloor-1)\ge0\).

Testing the 26 stored prices retains 9,434 fillings on 168 orbits. One integer second-moment direction leaves 9,416 fillings on 167. Permuting both families of inequalities by all 72 root symmetries leaves 9,372 on 166. The survivors file records the original representative identifiers and the full undirected multiplicity vectors. Its decompressed SHA-256 is recorded in [sym.json](sym.json). The final scan uses integer arithmetic, including the pricing of all 1,624 addresses. Floating-point optimization served only to discover the 26 prices and the test vector.

## Reproduction and formal boundary

From this directory on Linux or WSL run the following. The first command uses the Python standard library. The other integer checks use Python, a C++20 compiler and NumPy for the final symmetry products. They read the previous phase 64 and 66 inputs at their original relative paths. The optional discovery scripts require SciPy. [Full default driver](replay.py)

~~~sh
python3 -B replay.py
python3 -B kernel.py --lean /absolute/path/to/lean
~~~

The Lean 4.19 file defines physical six-bit vertices, coordinate half-edge lookup, square-freeness and edge count. It scans 12,236 concrete representatives with native reflection. The theorem Centered67.upper takes the earlier 132 upper bound and the coverage of the high-edge catalogue up to a coordinate chart as explicit premises. Centered67.construction kernel-reduces the actual 130-edge word in the theorem. The data are regenerated from the compressed inputs in a fresh temporary folder. The upper scan uses Lean.ofReduceBool, propext and Quot.sound; the construction uses propext alone. The 446 screening is verified by the separate integer programs. [Lean source](Centered67.lean) · [Kernel receipt](kernel.json)

A fresh Windows single-worker Lean build took 3.27 seconds wall time. The independent physical scan took 0.69 CPU seconds. The integral filling enumeration and local tests took about 2.7 CPU seconds including C++ compilation, the first pricing pass about 1.8, and the integer symmetry pass about 1.5. Candidate discovery took 13.6 CPU seconds for the price family and 3.0 for the moment direction. Separate bounded exploratory linear programs retained every half-axis group. These results leave the 683-edge existence question open.

