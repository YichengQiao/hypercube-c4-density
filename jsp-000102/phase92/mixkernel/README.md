# All 64 three-deletion, one-insertion formulas in the Lean kernel

The [previous physical reduction](../../phase91/mix3/README.md)
produces 64 Boolean formulas from 679 possible sets of endpoint
degrees and crossing bits. This directory proves that **every one of
the 64 full formulas is unsatisfiable**. It uses ordinary proof
terms and kernel reduction in Lean 4.19.0. The entry point in
[AllMix92.lean](AllMix92.lean) is

```lean
MixKernel92.all (i : Fin 64) (v : Nat → Bool) :
  ¬ MixKernel92.Model (MixKernel92.board i).1 (MixKernel92.board i).2 v
```

The [combined report](combined.json) records only `propext` and
`Quot.sound`. Each of the 64 kernel checks of core inclusion and
each of the 64 core contradictions is axiom-free. The model uses
the original DIMACS variable numbers. At every position from 1 to
the full clause count, at least one signed literal must be true.

**Boundary.** The theorem covers the complete materialized signed
formulas. Their agreement with the phase-91 DIMACS hashes is checked
in Python. The implication from an actual square-free graph with a
three-deletion, one-insertion repair to a model of some formula
still relies on the previous mathematical reduction and native
generators, including PySAT's cardinality encoding. This directory
does not formalize that implication or settle the existence of a
683-edge graph.

## Method

[archive.py](archive.py) checks the earlier input hashes, reconstructs
each ordered formula and calls drat-trim with `-c` and `-L`.
For each initial clause number used in an LRAT hint, extract that
clause at the corresponding one-based position in the original
formula. The multiset also agrees with the checker core after
ignoring literal order within a clause. The signed clauses in our
packets keep the original order. Every learned clause refers only
to initial clauses or earlier additions. The packet totals are
11,204 initial clauses and 1,323 additions across all 64 groups.

[MixKernel92.lean](MixKernel92.lean) generates an ordinary
contradiction proof for each indexed core. Denying a target clause
specifies the Boolean value of each of its variables. On a unit
hint, applying the earlier clause to these assignments forces the
remaining bit. A fully denied hint supplies the contradiction.
The elaborator builds lambdas, applications and local definitions.
Lean checks the resulting terms. Neither the DRAT checker nor
a compiled Boolean verdict is an axiom in this proof.

[dense.py](dense.py) regenerates all **4,717,289 clauses** from the
phase-91 models, checks their original DIMACS hashes and packs
consecutive groups of 32. The packing is independent of all core
IDs. Each group has uniform clause width, with zero padding.
A 17-bit digit is twice the absolute variable number plus one
for a negative sign. The exporter decodes every row independently
and compares the entire literal sequence. [Dense92.lean](Dense92.lean)
implements the same signed lookup through a binary tree of blocks.

For every index `i`, the generated module `Full<i>` contains
`MixKernel92.C<i>.core`, `.full`, `.count`, `.impossible`,
`.included` and `.noModel`. Kernel reduction proves that each
core ID is in range and its ordered clause equals the result of
the full lookup. `MixKernel92.subset` then transfers satisfaction
of the full formula to satisfaction of the core. The final module
combines the 64 contradictions, and `MixKernel92.indexControl`
checks a correct projection and rejects a flipped sign, an
incorrect clause index and index zero.

## Reproduction

From this directory, take an absolute path to Lean 4.19.0 as
`LEAN` and an empty output directory as `D`. Use Python 3 with
python-sat 1.9.dev25 for full input generation. GCC and the earlier
[drat-trim source](../../../proof/q6_recheck/drat-trim.c) are
needed only to regenerate the LRAT packets.

```sh
python3 -B archive.py
python3 -B full.py --lean "$LEAN" --export "$D"
python3 -B combined.py --lean "$LEAN" --objects "$D"
```

Alternatively run `python3 -B dense.py "$S"` with an existing empty
directory `S` under Linux/WSL. Pass `--sources "$S"` to `full.py`
to compile these same sources in Windows, using the Windows paths
for the directories and Lean executable. This was the tested route.
The driver compares all 66 source hashes and axiom lists with
[full.json](full.json). The final check compares the combined
statement and its source hash with [combined.json](combined.json).
Use a fresh directory for each complete build. The exported Lean
files and objects took 187,521,133 bytes combined, in addition to
74,855,415 bytes of source inputs.

To check only the indexed core contradictions, the Python standard
library and Lean suffice. Run

```sh
python3 -B run.py --lean "$LEAN"
```

This shorter route checks [cold.json](cold.json) and omits the
materialized full formulas. The optional `--ids 13` selects one
nontrivial case. The [packet file](packets.json.gz) is 171,202 bytes.
No SAT search is required by any default command.

## Measured cost

The full input generation under WSL took 10.20 CPU seconds.
Independent packet regeneration took 11.16 CPU seconds.
The 66 clean Windows Lean builds used 172.75 CPU seconds and
170.45 summed wall seconds. The combined theorem took 1.72 CPU
seconds and 1.73 wall seconds. The separate core-only run took
23.38 summed wall seconds. Timing excludes pilots.
