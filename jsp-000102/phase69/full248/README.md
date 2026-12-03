# Direct eight-cube extension of the 74 fixed near shores

**All 74 bounded runs returned UNKNOWN. This experiment excludes zero classes.** It decides only the fixed-shore case in an unlimited run. The class coverage of the 300-edge near shore with 52 edges in its heavy direction is the computational result in [near248](../near248/README.md). Each near isometry extends to the entire cube by acting identically on the far shore and the labelled outer crossings. The six ordinary column targets are equal, so all six coordinate permutations allowed by the pointed classification act on this decision domain.

Each starting chart and all 384 of its horizontal bits are recorded together with its 64-bit heavy hole word. Its sorted physical edges are hashed as the concatenation of two endpoint bytes per edge. The generator rechecks all 672 near squares and the actual ordered spectrum before fixing the 448 potential near edges, including absences. The first 1,024 variables are indexed by direction, then increasing lower endpoint. Each of the 1,792 coordinate squares supplies one negative clause. The 448 other seven-dimensional edges and 128 outer positions are free subject to those exclusions and the eight exact column sizes (85,85,85,85,85,85,88,85). Their corresponding quotas subtract the fixed near counts. In particular the far heavy column is 36, its other columns sum to 262 and the outer column is 85. A cardinality network compares each of the eight free lists to its quota. Assigning genuine threshold values extends a list of the required count to the network variables. The two comparison directions enforce both inequalities. These constraints allow arbitrary even and odd square occupancies on the free side. The implementation inherits the physical edge map and complete SAT witness check from phase67/eleven-pairs/extensions.py.

Each model contains 21,168 variables and 32,472 clauses, using 529,315 DIMACS bytes. With Python SAT 1.9.dev25 and CaDiCaL 1.9.5 the request was 3,000 conflicts per model. There were 222,074 actual conflicts, at most 3,007 in one model. The main run used 14.8488 CPU seconds, 14.8722 elapsed seconds and 67,344 KiB peak RSS. A two-model pilot used 0.4698 CPU seconds. A second complete read-only trial reproduced all 74 statuses, counts, model digests and solver statistics in 15.0038 CPU seconds. The underlying admission of particular near types to the A search remains a separate classification result.

For the control, mirror the first shore and select all 64 even-parity crossing sites. Fixing this 664-edge graph with its own column quotas gives SAT and zero complete squares. Exchanging one crossing site for a neighbor leaves every quota unchanged and produces three complete squares. Each directly violates a negative clause, and the fixed assignment is rejected. The variable far/outer experiment then uses the A quotas. No refutation was produced in those 74 searches.

## Reproduction

Use Linux or WSL and an importable python-sat 1.9.dev25. The required inputs are phase69/near248/catalogue.json.gz and classes.json.gz, plus phase67/eleven-pairs/extensions.py. The first command reconstructs each fixed graph and DIMACS digest and executes both physical controls. The second also repeats the conflict-limited runs, checking deterministic results. The third exports an explicit complete formula for row 0.

    python3 -B extend.py --hashes
    python3 -B extend.py
    python3 -B extend.py --export 0 > row-0.cnf

Rows are zero-based in catalogue order. replay-74.json gives the execution log, including the near bit patterns, per-row DIMACS digests, solver counters, per-row CPU and overall resource use. There is no Lean assertion of unsatisfiability for these formulas.

