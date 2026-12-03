# Facet recombination with separated star edits

**Maximum 682 in a finite construction family.** Use any two of the 48 seven-dimensional facets of three specified square-free 682-edge inputs. The two facets can come from different graphs, different cuts, or repeat. Independently in each, choose an arbitrary set of vertices at pairwise Hamming distance at least three. At each chosen vertex replace its entire seven-edge star arbitrarily, preserving square-freeness. Apply any relative cube isometry and choose all 128 joining edges freely. The maximum number of edges of a square-free result is 682. Keeping one original graph gives equality. The claim has neither a direction profile nor a square-parity restriction. It concerns these inputs only.

The inputs in order are phase56/layers-a/pool-299-0.edges, phase62/layers/source-legal.edges and nonodd.edges copied from the local phase32/construction/best-682.edges. Their even-square counts are 12, 0 and 12. All are physically verified in result.json. The phase51 translated-pair survey used many more fixed inputs. Here the scope includes arbitrary coordinate permutations and edits in both facets.

## Why maximum-cardinality stars suffice

Write the edited facets as L,R, identified with the same Q7. A joining set is a subset of its 128 vertices. The only new squares use two joining edges and one parallel edge on each side. Thus a valid joining set is independent in the common graph L∩R. A matching of size k in this common graph bounds the joining count by 128−k.

No square can contain two chosen centres on the same side since its diameter is two. Legality of each new star can therefore be tested independently at the original facet. For a chosen centre with fewer than the maximum legal number of legs, switch to any maximum legal star, preserving all other horizontal edges. Delete the joining edge there if necessary. Any new crossing square would use that site. At least one horizontal edge was gained and at most one joining edge lost. Repeat for all suboptimal stars on both sides. Ties between maximum choices must all be included. An unchosen centre need never be promoted. The resulting family, with only unchanged or maximum-cardinality stars allowed, achieves at least the former maximum.

The converse bound used in the main scan is similar. From any joining set of two edited facets delete the sites where a star changed, then use the original common graph. If a matching there has size k, the total is bounded by 128−k plus the edited horizontal count plus the number of changed centres. A repeated centre can be charged twice safely. This gives one bound per pair of original facets by independently maximizing the latter two quantities on each. Symmetry of the two sides and inverse relative isometries permit unordered pairs with repetitions.

## Two exhaustive scans

The primary scan builds the conflict graph on the seven legs at each vertex and keeps every maximum-cardinality legal choice. It tests 758,661,120 original placements. Two directional greedy matchings leave 46 placements for augmentation. Only 32 placements require examining edited variants. All 74 resulting target comparisons give the upper bound. The earlier same-cut scan rechecks 108,380,160 placements with no greedy prefilter.

The independent implementation builds all actual 672 squares in Python. It regenerates the modified facets from legal star subsets and checks every resulting graph. There are 96 records and 86 distinct labelled graphs after removing identical words. The direct scan covers **2,413,393,920** unordered variant placements, without the main scan's charge for changed centres. It indexes even endpoints by dropping bit zero, walks translations by Gray code and uses different greedy orders. Only two instances need the final breadth-first matching, whose edges are checked against both physical graphs and one another. No claim of 86 isometry classes is made.

The two exhaustive scans took 10.26 and 20.77 local CPU seconds including compilation. Largest child RSS was 316,140 KiB. The earlier single-star and same-cut runs took 4.03 and 13.07 CPU seconds. The printed Lean theorems Star74.dominates, Star74.baseBound and Star74.patch prove abstract independence transfer, the baseline count bound and legality of edits meeting disjoint faces. They take the support, size and separation assumptions explicitly. The cube specialization, orbit loops and matchings above are checked by mathematical argument and native programs. The module uses only Std and the axioms propext, Classical.choice, Quot.sound. It compiled in an empty directory in 0.94 seconds with Lean 4.19.0.

## Variable-facet walk

A separate heuristic made 2.4 million proposals, with 200 episodes of 4,000 steps on each seed. The Mersenne Twister seeds are 74681 through 74683. At each step choose a cut and optimize its joining sites by bipartite matching and alternating implications, occasionally forcing a missing site on, toggling a seven-edge star or translating a facet by one or two bits first. Keep only square-free graphs with at least 680 edges. Annealed acceptance weighs edge count, even squares and the minimum ℓ¹ distance of the direction counts to (88,85⁷). No translation was accepted. Changed 682-edge graphs up to Hamming distance 68 from their starting graph were visited. The best A distance was 1 and highest even-square count was 12 at 682. The walk took 20.49 CPU seconds. It yields no new lower bound, universal exclusion or isometry novelty claim. The A and D output files retain optimizers of the two respective statistics. All six raw lists have independent checks over 1,792 physical squares.

## Replay

Linux or WSL, Python 3.11+, g++ supporting C++20. The current directory is phase74/walk. Program costs include compilation. Larger timeouts may be required on slower machines. Only the optional last command requires Lean.

    python3 -B verify.py
    python3 -B full.py
    python3 -B independent.py
    python3 -B separate.py
    python3 -B stars.py
    python3 -B run.py
    lean -j1 Star74.lean

Sources and physical controls are listed relative to jsp-000102 in release.txt.
