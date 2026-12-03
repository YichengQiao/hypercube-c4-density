# On-demand Lean replay for the 141 root-1 zero-slack certificates

Each of the 141 orbit IDs has exactly one successful DRAT archive entry. The new index binds the orbit ID, physical hole mask, isometry weight, partition-slack threshold, complete DIMACS hash, proof hash and generated Lean source hash to that entry. The loader verifies all archive hashes against the original batch receipts before compiling any requested row. Every row starts from the same original fixed root and its 512 free physical slots. For the one retried case, row 515240, the loader takes the successful threshold-four proof.

From this directory, after restoring the phase 67 root-1 package and its phase 66 parent, run

~~~sh
python3 -B verify.py --list
python3 -B verify.py --row 68962 --lean /absolute/path/to/lean
python3 -B verify.py --row 515240 --lean /absolute/path/to/lean
~~~

Replace the row number with any ID printed by the first command. An optional sequential batch command is `python3 -B verify.py --all --lean /absolute/path/to/lean`. The addendum did not run that batch. The addition has a separate release list and does not modify the original tranche's frozen receipt.

For the chosen row the loader regenerates the full physical CNF, checks the archived compressed proof in C, produces LRAT, then compiles `Affine67.Board{row}.full_unsat` with Lean 4.19.0. The Lean result covers the complete signed formula and uses `Lean.ofReduceBool`; physical coverage, diagram enumeration and graph-to-formula extension retain their separate executable and mathematical checks. All 141 rows have actual C DRAT verification. Two specific rows have actual Lean compilation receipts: the earlier row 515240 and newly compiled row 68962. The other 139 have individually available inputs and the same on-demand entry point. The measured row 68962 replay took 3.072 CPU seconds and peaked at 599,168 KiB, excluding the small initial ledger scan. [New Lean receipt](row68962.json) · [Previously verified Lean receipt](../lean.json) · [All row and formula identities](index.json)
