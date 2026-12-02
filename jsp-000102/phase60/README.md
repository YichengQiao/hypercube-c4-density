# Twenty count patterns in the regular branch of Q8 profile (88,85,85,85,85,85,85,85)

**yicheng qiao · 3 December 2026** · [Supplementary paper](paper.pdf) · [LaTeX](paper.tex) · [Parent global decision](../phase59/global-cases/README.md)

The regular tournament case has exactly one dense six-face for each light-normal pair. Using the six-cube upper bound of 132, its four face counts are encoded by three ordered nonnegative deficits with sum at most three. The twenty possible triples form a necessary local table. [Lean sources and independent one-sided facet tests](tournament/README.md)

If the largest dense count is 129, the fourteen light-normal seven-facets each contain 298, 299 or 300 edges. Their respective heavy-direction counts are 49, 44 or 39. All 8,254 supplied facet types fail this case; the opposite layer was unrestricted. The other possible seven-facets still require investigation. Under the broader twenty-state restrictions 761 catalogue types survive.

[Root-orbit enumeration](roots/README.md) identifies the most symmetric of the three tournament charts. Its group of order 21 acts transitively on the dense six-faces. An exact CNF for that chart with maximum dense count 129 and the additional facet capacities has 49,242 variables and 382,798 clauses. A one-second Linux pilot returned UNKNOWN. [Generator](roots/minimal_dense.py) · [Recorded result](roots/pilot-2.json)

In a separate construction experiment, a new search run supplied a 304-edge seven-cube layer. We combined it with 131 specified 299-edge parents over 84,510,720 relative positions. The optimum with arbitrary deletions and arbitrary cross positions is 678. With the A horizontal direction counts it is 674 through each of six horizontal-size splits, including 300+298 and 301+297. Thirty-two explicit 674-edge inputs pass the full square test. [Exact hypotheses, witnesses and clean replay](layers/README.md)

From the repository root, enter `jsp-000102/phase60` and run the following. The Lean driver uses the phase-59 global sources and copies the pinned files to a fresh directory. The layer searches ship their own small inputs. Discovery of the optional timed SAT probe uses python-sat 1.9.dev25. Verification of the matrix and its DIMACS hash needs only Python.

```sh
python3 -B tournament/replay.py --lean /absolute/path/to/lean-4.19.0/bin/lean
python3 -B tournament/sieve.py
python3 -B tournament/audit.py
python3 -B roots/replay.py
python3 -B roots/minimal_dense.py
(cd layers && python3 -B audit.py)
(cd layers && python3 -B redistribute.py)
python3 -B build_paper.py --output /tmp/q8-regular-supplement.pdf
```

The table and facet double counts have Lean proofs on physical edges. The six-cube bound is an external input. The layer catalogue, the automorphism orbits, and the matching bounds have native independent checks. Neither the global regular case nor profile A has been refuted.

