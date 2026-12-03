# A 247-edge horizontal section at three twelve-hole cuts

**Of the 109 tables in [BASE.md](BASE.md), 106 require an impossible seven-dimensional section.** The remaining table IDs from this test are 114, 256 and 384. Each asks for 246 horizontal edges on all three selected sides and makes zero queries here. A section feasible in isolation would still need to agree with the other two on their intersections. The separate test of the three 246-only tables is outside this archive of 120 refutations.

## Coverage and symmetry

Assume profile A and three light directions each cutting off twelve of the forty missing heavy edges. Use the orientation and preceding finite catalogue results of [BASE.md](BASE.md). For each selected positive side requiring 247 horizontal edges, name the other two selected directions 4 and 5 in increasing original order. The heavy axis is 6. The hole mask has one bit for each address 0 through 63. Concatenate the four 16-bit masks from low to high, using bit 4 as the less significant cell bit. A query specifies four hole counts, the two marked column sizes, and eight exact group totals. The groups in order are

* All edges in directions 0 through 3 in each cell 00, 01, 10, 11, across both heavy sheets.
* Direction 4 edges at bit 5 equal to 0, then 1.
* Direction 5 edges at bit 4 equal to 0, then 1.

The 32 distinct queries have 1,628 occurrences of physical records satisfying the eight upper bounds from `geometry247.generate`. Each such record also specifies the sizes of the remaining four columns. Sort these four sizes, enumerate all permutations giving that order, and minimize the hole word over the permutations and all sixteen translations of these four coordinates. These isometries preserve the eight group totals. Also consider exchanging directions 4 and 5. This swaps their quotas, reorders the four masks as (0,2,1,3) and the eight totals as (0,2,1,3,6,7,4,5). Taking the smaller full tuple gives 120 distinct charts with 31 distinct mask and column-size pairs. The archive stores all links from row ID to query and from query to chart. Every queried side must be feasible.

## Exact physical formulas

`phase68/next12/labelled.py` assigns two Boolean variables to each base edge, one on each heavy sheet. It forbids the 480 horizontal squares and enforces the 192 heavy-square conditions with heavy edges fixed by the mask. It enforces six column lower bounds. For each of the eight new groups, count losses from the capacity of its base edges. If either endpoint is a hole, capacity is two and each absent copy is a loss. Otherwise capacity is one, the copies cannot both be present, and the loss is exactly the conjunction of their two absences.

For a required loss total d, retain thresholds 1 through d+1 after each literal. A threshold j is true precisely when the previous threshold j was true, or the current literal is true and the previous threshold j−1 was true. Initialize threshold zero to true and all higher thresholds to false. Four clauses implement each equivalence. Require threshold d and forbid d+1 at the end. This gives exactly the requested group count. The eight groups partition the 384 physical variables and their quotas sum to 247. The six directional lower bounds also sum to 247, hence all are exact. A feasible physical graph extends to the counters by setting actual thresholds and losses, including the forward-only directional counters.

## Checks and trust boundary

`proofs247.json.gz` (788,678 bytes) stores the full textual DRATs, formula digests, chart parameters, query links and remaining IDs. Every formula passed the independent C checker. Optional Lean replay reconstructs the same full clause lists, asks the C checker for LRAT, compacts the traces, and includes the full clauses, core clauses, core indices and compact traces in ten generated modules of twelve charts each. `Holes68.checked` verifies the projection of each full list onto its stated core and checks the LRAT proof. `Holes68.fullUnsat` lifts this contradiction to the full list.

Module `Three247` exposes `Holes68.Three247.boards` in archive order, IDs 0 through 119. Each packet has its hole word and a goals list of six column sizes followed by eight group totals. `Holes68.Three247.count` proves the list length is 120. `Holes68.Three247.noAssignment` proves that no Boolean assignment satisfies any member's full clause list. Its reported axioms are `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`. The checks use `native_decide`. The catalogue coverage, the isometries and the equivalence to the graph question remain external to this Lean theorem. The theorem does not certify the metadata as an interpretation of the clause lists.

The positive control reorders a witness from `../middle/controls.json.gz`. Its seven column sizes are (40,40,42,42,41,42,52), matching a negative chart's column sizes. Its four hole counts are (4,2,2,4), outside the required triple-cut pattern. Its eight totals are (42,40,40,42,21,20,20,22). The saved 299-edge list passes all 672 square tests. A complete Boolean assignment in `control247.json` satisfies all 6,610 clauses on 2,328 variables, with the first 384 values fixed to the actual edges.

## Reproduction

Run from this directory on Linux or WSL, with Python 3.10+ and GCC. The default checks do not require a SAT solver.

    python3 -B control247.py
    python3 -B solve247.py
    python3 -B lrat247.py --lean /path/to/lean

The last command requires Lean 4.19.0, commit 6caaee842e94. On WSL the Windows executable also works with `python.exe` on PATH. Add `--export /path/to/new-directory` to retain the complete generated project, including compiled modules and the order in `modules.txt`. `lrat247.json` records generated source and input digests, module outputs, sizes and timing. Each command accepts `--record` to replace its own receipt. Regenerating the SAT and DRAT data requires python-sat with CaDiCaL 1.9.5.

Discovery and C verification took 9.021 CPU seconds and 10.116 elapsed seconds. A separate read-only C replay took 8.021 CPU seconds and 9.124 elapsed seconds, with maximum child RSS 64,508 KiB. Positive control replay took 0.0084 CPU seconds. The successful LRAT conversion and sequential Lean run took 33.126 CPU seconds and 44.385 elapsed seconds, with a maximum Lean working set of 587,404 KiB. The full clause inputs total 9,941,936 bytes, the cores and indices 419,111 bytes, and the dense LRAT traces 985,974 bytes. These timings exclude preliminary trials and an aborted invocation using an unsupported Lean memory option. The released driver checks peak memory after each module.

