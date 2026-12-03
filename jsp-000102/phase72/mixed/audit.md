# Independent audit of the six-cube layers with 130 edges

The audit concerns only spectra compatible with the inherited 248-edge ordinary part on the near facet, a far layer of 132 edges, and ordinary column totals 85. It covers minimum layer column sizes 18, 19 and 20. It gives no conclusion about minimum 21 or extension to an eight-cube.

| Minimum | Candidate spectra | Nonempty spectra | Rooted physical words | Isometry classes | Labelled layer graphs |
|---:|---:|---:|---:|---:|---:|
| 18 | 11 | 4 | 121,881 | 13,846 | 614,330,880 |
| 19 | 12 | 10 | 194,972 | 164,199 | 7,555,791,360 |
| 20 | 9 | 9 | 1,820,564 | 349,357 | 15,971,763,456 |

The check covers 2,137,417 rooted words and 527,402 classes. [audit.json](audit.json) gives hashes of the uncompressed inputs, counts by spectrum and stabilizer, and measured costs.

## Why the rooted enumeration covers the branch

Compute the candidate counts by permuting the six coordinates of the near counts against the 132-layer counts and subtracting both from 85. The independent program reads actual edges from the near representatives and actual column words from the 132-layer atlas. It uses no output from the spectrum computation in `roots.py`. Sorting the residual vector is legitimate at this stage because the question is only whether each **layer** occurs. The eventual joint placement still needs to respect all six quotas in a single coordinate frame.

Cut the 130-edge layer along a minimum axis and put its smaller side first. The five-cube extremum 56 forces the pairs $56+56$, $55+56$, and either $54+56$ or $55+55$ for minima 18, 19 and 20, respectively. For a smaller side of size 55 or 56 take a representative of its full cube-isometry orbit. Retain **all** positions of the larger side. The imported atlas contains 557 five-cubes of these sizes. Both checks recover their orbit sizes, and the independent check confirms that no two are isometric.

For a smaller side of size 54 choose a minimum axis in that five-cube. Its size is at most ten. By the four-cube upper bound 24 the two resulting layers have at least 20 and 22 edges in increasing order. Fix the smaller four-cube up to isometry and retain all larger-layer positions. These lower four-cube lists are themselves obtained by minimum-axis splitting down to exhaustive three-cube words. For a four-cube of size $e\ge20$ the two three-cubes sum to at least $e-\lfloor e/4\rfloor\ge15$, so the thresholds six and eight suffice by the three-cube maximum nine.

On each cut the allowable crossing sites form an independent set in the intersection graph of the two layers. A matching larger than the number of holes rules out all choices. Otherwise, one may choose any subset of the even sites and then any subset of the odd sites outside its neighborhood, retaining the required total. This is precisely the logic of the six-cube enumeration. The ordinary column counts are already fixed by the layers. The minimum-column and spectrum filters therefore lose no layer in scope.

These arguments use the completeness of the high five-cube atlas and the two preceding near and far catalogues. The independent check reads those inputs. It does not regenerate them or rerun the initial search through the possible *pairs* of five-cubes.

## Independent test of each orbit and frequency

The second labelling algorithm marks vertices by incident column sizes and presence flags, refines the mark using its neighbors, and tries every maximal-marked vertex as origin. At each such origin it tries all orderings of equal-marked axes. It compares the resulting **entire edge words** and counts how often the largest word occurs. The marks are invariant under signed permutation. Any ties, including collisions in the unsigned mark arithmetic, enlarge the search and cannot identify different edge words. Isometries carrying the graph to the same largest word form a coset of its stabilizer. Their number is thus the stabilizer order.

For a representative $G$, count every choice of minimum normal and smaller side, including both sides on ties. When the smaller side $A$ has size 55 or 56, exactly $|\mathrm{Aut}(A)|$ coordinate maps carry it to its chosen atlas representative. When its size is 54, sum $|\mathrm{Aut}(B)|$ over the minimum normals and smaller four-cube sides $B$ of $A$. The normal, side and residual coordinate map uniquely determine the isometry. The resulting number $m(G)$ must satisfy

$$m(G)=|\mathrm{Aut}(G)|\,f(G),$$

where $f(G)$ is the number of distinct rooted words of $G$.

The independent checker verifies this equality and the orbit size $46,080/|\mathrm{Aut}(G)|$ for every representative. It checks all 240 squares of each representative, confirms 130 edges, verifies that the representatives are distinct, and separately classifies every original word. It checks the actual rooting convention, uniqueness of raw words, and that every stated multiplicity is exhausted. The numbers of isometries summed over representatives are 129,988, 195,759 and 1,845,021. This check can detect missing rooted words within any listed orbit. Completeness against an entirely missing orbit relies on the enumeration argument and its implementation above.

## Reproduction

On Linux or WSL with Python 3 and G++ supporting C++20, pass the directory containing the three pairs of earlier outputs.

~~~sh
python3 -B audit.py --inputs /path/to/words
~~~

The default scratch location is the project's `.publication-work`. To regenerate the required inputs, set `dir` to a new writable directory and use the following separate upstream computation from this directory.

~~~sh
for k in 18 19 20; do
    python3 -B roots.py --lo "$k" --hi "$k" --stride 1 --output "$dir/r$k.gz"
    python3 -B canon.py "$dir/r$k.gz" "$dir/v$k.gz"
done
python3 -B audit.py --inputs "$dir"
~~~

The independent run, starting with the six existing input files and compiling its own C++ verifier, took 10.811 CPU seconds and 11.982 elapsed seconds. Peak child memory was 313,432 KiB. The audit does not use a GPU or Lean.
