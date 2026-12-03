# Exploratory matching test on the 300-edge near side

Fix an ordinary coordinate in a square-free profile-(88,85,85,85,85,85,85,85) eight-cube. Its near seven-cube is assumed to have 52 heavy and 248 ordinary edges. Suppose the two ordinary six-cube sheets on the opposite side have **131 edges each**. Under these conditions the near graph cannot be representative **0 or 3** in the ordered [74-class list](../../phase69/near248/catalogue.json.gz). The index is zero-based in checked.representatives. There is no condition on the heavy counts on other cuts. This is a native computational exclusion conditional on the [131-edge catalogue](../../phase64/census/) and the [near classification](../../phase69/near248/). It does not handle the alternate 130+132 split, other near representatives or a 247-edge near side.

## Replay

```sh
python3 -B spectra.py
g++ -O3 -march=native -std=c++20 control.cpp -o /tmp/control72
/tmp/control72
```

The first command recompiles spectra.cpp, checks the four completed rows of result-0-4.json and uses no solver. The second program independently tests both matching routines against brute-force independent sets for every subgraph of a three-cube under three site masks. All 12,288 tests passed. Use 64-bit Linux/WSL, C++20 and Python 3.10+. Work on a copy for new data using optional flags --start, --stop, --time and --record.

## Method

Denote the near horizontal sheets by N0,N1 and the far sheets by F0,F1. The near list has 124 edges on each sheet in all 74 cases. Each candidate F is an arbitrary relative signed permutation of an atlas representative. For each ordered F0 spectrum, subtract from the prescribed six far column totals to get the uniquely required F1 spectrum. Reduce no physical orientations by this operation. Each of the four tested charts has 328 possible ordered quota pairs.

Let X0,X1 be the join sets for the two sheets and Y the far heavy selection. These must respectively be independent in N0∩F0, N1∩F1, F0∩F1. They require |X0|+|X1|≥85 and |Y|≥36. Hence the first two matching numbers sum to at most 43. For each spectrum and sheet minimize its matching number over every eligible relative orientation, clipping the minimum from above at 25. Greedy disjoint edges can only raise a certified lower bound. On a second pass retain every placement that, with the opposite sheet's clipped minimum, could still meet 43. Equal labelled graphs are deduplicated exactly. This step moves the near sheet into the atlas frame, then transports the far sheet back for the common test.

For each pair, screen the far heavy graph by matching. With the selected near heavy sites H, square-freeness also requires X0∩X1∩Y∩H to be empty. Compute a maximum independent set of each of the three graphs on its currently allowed sites by augmenting paths and alternating reachability. The bipartite matching gives the rigorous size bound. If the bounds fail, reject. If all three chosen sets and H contain some site, branch by excluding that site from each of the three sets in turn. The three branches cover any actual solution. A node cutoff of 100, or a row exceeding 160,000 actual post-screen tests, **retains** untested cases. No cutoff occurred in either excluded chart.

| Near ID | Spectrum pairs surviving | Physical pairs tested for far capacity | Passing that test | Open |
|---:|---:|---:|---:|---:|
|0|6|16,896|16,896|0|
|1|45|1,087,115|335,442|176,040|
|2|44|749,346|284,994|124,996|
|3|12|17,520|17,520|0|

The four-row discovery batch used 48.649 CPU seconds, including compilation and the interrupted beginning of the next row. Peak child RSS was 313,164 KiB. Preliminary runs cost about ten CPU seconds. The control cost 2.117 CPU seconds. There is no Lean or DRAT claim. The most promising improvement is to precompute the forced vertices of maximum independent sets in the first two graphs when the two matching numbers sum to 43. These force immediate exclusions from Y and can be reused across many pairings.

