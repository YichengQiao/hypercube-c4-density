# Lean checks for the row-401 SAT certificate

The theorem `RUP57.full_unsat` excludes every Boolean assignment to the signed, one-based DIMACS formula for repair representative 401. The formula has 20,739 variables and 40,646 clauses. Its link to a square-free 683-edge graph is a separate mathematical step. The physical exclusion in [Excludes401.lean](../physical/Excludes401.lean) uses an independently checked physical score bound.

## Complete certificate

[extract.py](extract.py) reads the original [CNF](../spins/401.cnf.gz) and [LRAT trace](../spins/401.lrat.gz). It checks their uncompressed SHA-256 digests, the DIMACS header, literal ranges and terminators. Starting from the empty clause it follows positive RUP hints backwards. The resulting proof uses 2,635 original clauses and 5,379 additions with 461,506 hint references. Renumbering clause identifiers preserves the order of the selected original clauses, literal signs, propositional variables and order of every hint list. An earlier deleted clause can stay in the database because each retained inference names its own premises. The extraction also checks each ordered propagation independently in Python and compares the selected input clauses as a multiset against the separate [trimmed core](../spins/401-core.cnf.gz).

[RUP401.lean](RUP401.lean) embeds the extracted text. For every assignment it proves the equivalence needed between a satisfied signed clause and a satisfied Lean standard-library clause. The library's actual `LRAT.check` returns true on the entire extracted proof. A second checked identity projects the original input at the listed positions and yields exactly the core. A general membership lemma then transfers unsatisfiability to the original input. Both closed computations use `native_decide`. The reported axioms for `RUP57.core_unsat` and `RUP57.full_unsat` are `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`; the last accounts for compiled reflection. [Lean 4.19.0 LRAT checker](https://github.com/leanprover/lean4/blob/v4.19.0/src/Std/Tactic/BVDecide/LRAT/Checker.lean)

## Independent kernel computations

[KernelRUP.lean](KernelRUP.lean) proves soundness for an ordered list of signed unit-propagation premises. It starts with the target clause false. A named clause either produces a contradiction or forces its sole remaining literal. A step with two available literals cannot advance this checker. Removing the second hint from the first actual inference destroys its conflict, as checked by `KernelRUP57.incomplete`.

[samples.py](samples.py) independently reconstructs the first twelve inferences, the longest inference (650 hints) and the final empty-clause inference (425 hints) from the original trace. The fourteen kernel proofs cover 1,118 hint references. Each theorem assumes its named premises hold and proves its target clause. Their printed axioms contain only `propext`, `Classical.choice` and `Quot.sound`. The dependency closure of the final empty-clause inference is verified by the complete compiled-reflection proof above.

## Replay

Use Python 3 and Lean 4.19.0. The default command verifies the full LRAT trace and the first pure-kernel control. The second also regenerates and compiles all fourteen independent kernel tests. Each invocation builds in a fresh temporary directory.

```sh
python -B replay.py --lean /path/to/lean
python -B replay.py --lean /path/to/lean --samples --receipt my-run.json
```

The [cold run](cold.json) took 50.912 wall seconds on Windows. The three compiler invocations used 1.703, 0.984 and 47.172 CPU seconds, respectively. The largest compiler process used 636,289,024 bytes. The receipt gives hashes of the input, each derived text and the compiled Lean sources. The original CNF digest is `d1e3359f1c7366c0163a90542cd087952cfd4e25b5e26000b53a735a49be394b`; the original LRAT digest is `07f29762239983607644f1aef2b7418e61ca2af0d6a91a1f6bc781bef95e1ba3`.

## Physical chart

The independent normalization program [chart.py](chart.py) takes record 401 of the [phase-56 ledger](../../phase56/ledger/remaining.txt.gz) with zero-based indexing. It uses the [self-contained signed-coordinate normalizer](../canonical_key.py), which implements the phase-47 normalization, and emits the explicit [physical chart](../physical/Chart401.lean). From Linux or WSL, run `python3 -B chart.py` to compare the installed source to an independently regenerated chart. The vertex map first XORs the input with 9 and then reads old axes in the order `[1,4,2,7,5,6,3,0]`. The chart verifies the permutation of all 1,024 physical edges, the side incidences of all 1,792 physical faces and the parity support on all 53 defect squares. Its two final theorems apply the imported physical exclusion to the normalized chart and to every physical relabeling. The chart build requires the earlier `Bridge` module and the phase-57 `Excludes401` module.

The [chart compilation receipt](chart-cold.json) records 51.495 wall seconds, 51.016 CPU seconds and 4,812,853,248 peak bytes. The chart and its parity-transport theorem use the standard axioms only. The compiled `canonical_excludes` and `canonical_orbit_excludes` inherit `Lean.ofReduceBool` from the version of `Excludes401` used for this run. The receipt pins that imported object's SHA-256.
