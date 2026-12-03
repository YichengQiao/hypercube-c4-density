# Profile A with two light axes having twelve-hole sides

All four bounded solver runs returned **UNKNOWN**. Both geometric branches remain open.

Choose any two light coordinates with a side containing twelve missing heavy edges. Relabel the heavy axis as bit zero and the two light axes as bits one and two. Independently complement these two bits to put the designated sides at zero. This cube isometry preserves the edge profile and all square constraints. For an intersection of k holes, the cell counts in order 00, 01, 10, 11 are k, 12−k, 12−k, 16+k since there are 40 holes overall. The upstream [quadrant reduction](../quadrants/README.md) leaves k=4 or 5. The experiment covers only the branch where at least two such sides exist.

The input is the sharp full-A formula and its recorded digest. Every physical edge remains a choice subject to the upstream constraints and four new unit clauses. The script independently reconstructs each cell from the 32 lower endpoints 8j+2a+4b of heavy edges, with bits a and b in the order above. It recreates and checks the four complete PySAT totalizer blocks against the corresponding clauses of the parent model. A negative threshold forces at most 32 minus the specified hole count selected per cell. Their four upper bounds sum to 88, so equality in each follows from the exact heavy quota. Conversely actual threshold bits extend every assignment of the specified counts. All 33 possible input counts for each of the four clips of each model are checked with an isolated solver, giving 264 controls.

Both DIMACS instances have 16,496 variables, 81,634 clauses and 1,646,373 bytes. CaDiCaL 1.9.5 and Glucose4 were each asked for 45,000 conflicts per model. The recorded actual conflicts were 45,000 and 45,029 for k=4, then 45,000 and 45,031 for k=5. The full experiment used 10.0986 CPU seconds, 10.1231 elapsed seconds and 74,232 KiB peak RSS. There is no refutation or positive 683-edge witness from these trials.

Use Python 3 on Linux or WSL with python-sat 1.9.dev25. The script needs phase69/quadrants/full_a.py and sharp_a.json plus phase56/decision-a/model.py and type-a.cnf.gz. The default is a read-only check of the two encodings and all corner tests. The second command repeats the solver runs. The export argument specifies k.

    python3 -B trial.py
    python3 -B trial.py --solve
    python3 -B trial.py --dimacs 4 > four.cnf
    python3 -B trial.py --dimacs 5 > five.cnf

The ordered physical groups, exact unit literals, both complete DIMACS digests, solver statistics and costs are in trial.json.

