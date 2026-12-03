# A genuine aligned pair and 39,424 matching checks

The complementary quotas are simultaneously realizable by two free seven-cubes. In [best.edges](best.edges) they support 75 joins, giving 673 edges with profile $(85^6,88,75)$ in the input coordinate order. The universal upper bound for the number of joins with these quotas is 84 by the new exclusion. We have not determined the best value over both variable layers.

A search with a relaxed outside quota found [four near chambers](hit-25-72.json). A separate SAT problem fixed these and the far facet, then found [670.edges](670.edges) with 72 joins. With this 297-edge near facet fixed, try every one of 77 far facets, all four permutations among equal-quota axes and all 128 translations. Maximum matching of the two-layer intersection gives the best legal joins. Among the 39,424 placements the largest number is 75 in four cases. This optimum applies only to the stated near facet and declared far catalogue.

Run the following without SAT dependencies on Linux/WSL.

    python3 -B maximize.py
    python3 -B control.py

The first checks the physical quotas and freeness of the near layer and all 77 far layers, compares the histogram and exports/checks the full graph. The second generates a disjoint matching and an independent set in each actual physical intersection. It independently checks each edge and site, checking that their two sizes sum to 128. It also requires all 39,424 frame indices to occur exactly once. The 23,927,088 bytes of matching and site certificates are reproducible, with the digest in [control.txt](control.txt). No matching solver is trusted for this control.

Optional rediscovery with python-sat uses `python3 -B hunt.py 25 700 72` and `python3 -B realize.py hit-25-72.json`. Use a separate copy because these commands write discoveries. The first uses only a sampled subset of the more restrictive 85-join admissibility records. Its chosen arrays may vary with the Python version. It is suitable only for positive controls. Unsuccessful probes for 84 to 80 joins at component 0 and 79 and 76 at component 25 were capped. They prove no bounds.
