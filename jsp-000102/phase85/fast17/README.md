# Nine crossings at 57 defects

A square-free 683-edge eight-cube graph with 57 even squares and minimum directional incidence nine has distance below 17 from the all-odd edge labellings. This result uses the [geometric census and initial screen](../vnine/README.md), including the separate radius price for its final 19-edit word. No direction profile is required.

## Coverage

The 75,973 upstream representatives include 49,764 direct exclusions, one radius exclusion and 26,208 remaining words. [ledger.py](ledger.py) verifies the three upstream plaintext SHA-256 hashes and the exact ordered indices at each stage. The consecutive counts of remaining words in waves 0–2 are 9,714, 1,517 and 110. Three alternative plans in waves 3–5 overflow the width bound on all 110. Larger search limits and alternative orders in [last.json](last.json) reduce 110 to 8, 7, 4 and zero. Only a completed exclusion strictly below its node limit counts. Thus the entire terminal uses the physical square and degree scores.

As a **separate** cross-check on the 110, [marks.json](marks.json) applies the [edit-role method](../triple17/README.md). Its 216,632 labels all fail at depth limit 24, with 222,203 nodes. The role route invokes additional prior results, including the defect floor. The complete spin exclusion does not need those role assumptions.

## Why the byte calculation is safe

Use the spin representation and degree refinement of [the three-crossing calculation](../triple17/README.md). A free 683-edge graph must attain empty squares minus opposite-pair squares minus the nonnegative vertex charges equal to one. A full square earns −58. Each of the 57 even-square factors can contribute at most one, and each coarse degree factor at most zero. All input values fit in a signed byte. Eliminating a variable consumes its incident factors and creates one maximizing message. Thus separate live messages use disjoint original factors.

Assign each term the number of square factors it contains. A message and each partial sum are bounded above by that allowance, even after saturating a negative sum at −128. Their total allowance is at most 57, so positive byte overflow is impossible. Capping a branch penalty (maximum minus chosen score) at 127 decreases the cost. Inductively the coarse score of every fixed assignment, plus all its stored branch penalties, is at most the root message. This argument uses the actual summation order and does not assume associativity of saturation. The additional conditional degree charges and the final budget are ordinary integers. Omitting charges or replacing them by lower bounds can only enlarge the candidate set. The choice of variable order affects run time but does not restrict assignments. The first spin may be fixed to zero by global complement symmetry.

[Clip85.lean](Clip85.lean) proves this arithmetic bound for legal abstract expression trees in `Clip85.upper`. It imports Std. Lean 4.19.0 reports only propext, Classical.choice and Quot.sound. The geometry, formation of the factors, implementation of the native instructions and decisions for actual words remain outside that theorem. The scalar path below avoids the byte saturation, half-table lookup, cached planner and accelerated degree evaluation. It shares the same mathematical relaxation and search.

## Reproduction

Use Linux or WSL, Python 3.10+, GCC C++20 and x86-64 BMI2, POPCNT and AVX2. Retain the sources and inputs referenced by the earlier phase85 workers. From this folder run

    python3 -B ../vnine/replay.py
    python3 -B replay.py
    lean Clip85.lean

The default here recompiles in a temporary directory and repeats every successful elimination. The alternatives are

    python3 -B replay.py --all
    python3 -B replay.py --scalar
    python3 -B replay.py --sample
    python3 -B replay.py --marks
    python3 -B replay.py --summary

These respectively repeat all attempted plans, check every successful exclusion using scalar tables, sample each wave plus every last-stage success with scalar tables, regenerate the separate last-stage role test, or check ledger continuity without rebuilding. The six waves took 309.03 CPU seconds, the last spin stages 27.32 and the alternative role route 4.71. These costs exclude spin compilation, earlier geometry, pilots and repeat checks. Clean scalar sample verification took 30.89 CPU seconds including compilation. It agreed on all eight fields for 196 cases of waves 0–2 and all 110 final decisions, and confirmed 330 width overflows. The complete scalar rerun was not performed.

## Performance pilots

[focus5.json](focus5.json) and [focus7.json](focus7.json) record evenly spaced samples of 256 length-17 rows each from the [open census](../open17/). The respective remaining counts were 10 then zero, and 24, 4, 4 then zero. Worker times were 0.93 and 1.53 CPU seconds. These small samples alone give no full-branch conclusion. To recheck the samples, choose a fresh directory and run

    python3 -B fast.py /tmp/worker85
    python3 -B byte.py /tmp/worker85
    python3 -B planner.py /tmp/worker85
    python3 -B focused.py /tmp/worker85 5
    python3 -B focused.py /tmp/worker85 7
    python3 -B trial.py /tmp/worker85 9

The last command compares five implementations on 256 actual nine-crossing words. For each pilot the sample file contains the full input's plaintext hash, original indices and actual words. To check selection against a regenerated source, run `python3 -B sample.py PATH V 256` using its gzip path and incidence.
