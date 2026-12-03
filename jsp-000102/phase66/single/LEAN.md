# The signed root-zero formula

The root-zero ledger has a single remaining row, numbered 261915, with physical hole mask `20814020c1242441` and orbit weight two. The strength-24 formula fixes the 302-edge facet and the fourteen far heavy holes. Its 512 physical decision variables encode all 384 far light edges and all 128 joins. The independent coordinate scan visits all 1,792 squares and checks that the 880 clauses left after substitution agree, including multiplicities, with the geometric formula builder. The capacity rules and exact direction sums give 22,242 total variables and 115,871 clauses. The frozen affine report explains the extension argument for those rules. [Physical and capacity argument](../affine/README.md) · [Discovery receipt](runs.json)

The replay rebuilds the complete DIMACS, checks its SHA-256 and that of the archived DRAT, checks the DRAT in C, regenerates an 8,099,282-byte LRAT trace and compiles the signed-formula theorem `Affine66.Root0Board261915.full_unsat` in Lean 4.19.0. The theorem uses `Lean.ofReduceBool`. Its statement certifies the entire signed formula. The physical reduction and enumeration of the supporting geometric cases have separate executable checks. The measured route took 5.2409 CPU seconds and 7.9167 seconds elapsed with 658,148 KiB peak resident memory. Closing both labels leaves root one as the only open proper-affine-span root, with 2,007 orbits and 3,988 labels. [Formula and LRAT hashes and axioms](lean.json)

The updated ledger drops exactly the two root-zero labels. [Remaining 2,007 physical orbits](remaining.txt.gz) · [Ledger digest](front.json) · [Five sample formula sizes for root one](sizes.json)

From this directory, with the same dependencies as the affine replay, run

~~~sh
python3 -B lean.py --lean /absolute/path/to/lean
~~~
