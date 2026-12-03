# Eleven missing edges in a specified direction of the seven-cube

This directory proves that **none of the 355 listed pairs of a physical eleven-hole mask and six directional quotas totalling 245 admits a square-free completion**. The Lean result allows arbitrary choices for all 384 horizontal edges of the two six-cubes. The 53 vertical edges are the complement of the specified hole mask. The physical theorem is `Holes68.H245.noPhysicalBoard`.

The neighbouring enumeration proves that a seven-cube with 53 specified-direction edges and at least 245 horizontal edges would produce one of those 355 pairs. Its 3,182 records retain the direction labels through canonicalization. Combining that coverage with the physical refutations gives at most 244 horizontal edges, hence at most **297 total edges**. The upper bound's coverage step is executable evidence outside this module's Lean refutation. The separate physical construction used for the matching lower bound is recorded in the neighbouring directory. [Enumeration and source data](../eleven/general.py) · [Canonical cases](../eleven/245.json) · [Upper-bound and witness module](../eleven/Paper68.lean)

## Actual graph and counter semantics

There are two copies of the 192-edge six-cube. In each copy, edge IDs run first over the six axis bits, then over the 32 increasing lower endpoints whose bit in that axis is zero. For any base edge with both vertical endpoints present, at most one of its two horizontal copies can appear. A new Boolean variable records when both are absent. This edge has one available slot. If either endpoint is a hole, both horizontal edges are individual available slots, each contributing one loss when absent. On an axis the selected horizontal count plus its number of losses equals the available slot count. A direction lower bound is therefore an upper bound on its loss count. Deletion within a direction can reach an exact specified quota whenever all six lower bounds hold.

The CNF enforces all 480 horizontal square constraints; the 192 remaining vertical square constraints are incorporated in the one-slot rules or already broken by a hole. Every auxiliary counter variable is interpreted as a threshold on the true number of losses in a specified prefix of one axis. Under these interpretations, the proof of `Holes68.Physical.graphToFormula` derives each signed clause from the physical hypotheses. This general lemma depends on `propext` and `Quot.sound`. The 355 input checks decode every literal of every complete DIMACS formula under its actual variable labels and reflect equality with the corresponding list of justified rules. They validate the LRAT trace and check that the refuted clauses occur at their stated positions in the **full** formula. Thus `Holes68.H245.noPhysicalBoard` and `Holes68.H245.allFullUnsat` depend on `propext`, `Classical.choice`, `Lean.ofReduceBool`, and `Quot.sound`. The reflection checks use Lean 4.19.0 at commit `6caaee842e94`. [Semantic proof](Bridge68.lean) · [Full-formula projection and LRAT soundness](Check68.lean) · [Per-case formula and trace hashes](bridge245.json)

## The earlier 246-horizontal ledger

The earlier profile-A reduction produced 83 distinct fully labelled pairs on 55 hole masks, with directional quotas totalling 246. Each formula includes every horizontal choice and only the physical square and direction constraints. All 83 were UNSAT using plain CaDiCaL 1.9.5 via PySAT, with 20–495 actual conflicts per case. Their 83 trimmed compressed DRATs total 192,579 bytes. Generating them and verifying each with the C checker took 7.18 CPU seconds. A separate cold reconstruction of all formulas and C replay took 3.86 CPU seconds. For each of the 55 masks, a genuine square-free seven-cube with 192 horizontal edges and 53 verticals and a same-count graph containing a square give positive and negative encoder controls. An independent physical checker counts four-cycles by common neighbours. [83-case proof ledger](raw.json) · [Positive and negative controls](controls.json)

The 83 complete signed formulas have the independently compiled Lean result `Holes68.allFullUnsat`. Their individual graph-to-formula label checks were not included in this build. The 355-case physical theorem above supplies the stronger bound at 245 without using this earlier 83-case list. [83-case Lean receipt](lean.json)

## Reproduction

Start in this directory after restoring the neighbouring `eleven` and `joint` data. The scripts use Python 3, python-sat, GCC, the project source `proof/q6_recheck/drat-trim.c`, the stage-61 `shore/compact.py` converter, and the stage-63 `localproof/LocalCaps63.lean`. Paths to the Lean executable should be absolute. Linux and WSL are supported for the driver. The versions and commit are checked independently of the target triple. The commands below run read-only.

~~~sh
python3 -B controls.py
python3 -B solve.py raw --limit 5000
python3 -B lean.py --bridge --horizontal 245 --lean /absolute/path/to/lean
~~~

The last command covers all 355 complete formulas and their physical extension arguments. It verifies each prior DRAT, extracts the LRAT dependency core, checks the positions of core clauses in the complete formula in Lean, and checks all physical clause labels. One sequential build used **141.836 CPU seconds**, **193.931 wall seconds**, and **811,916 KiB peak Lean memory**. Of the CPU total, 124.124 seconds were charged to the Lean processes.

Two optional read-only runs reproduce the earlier complete-formula-only receipts. The 83-case run used 19.160 CPU seconds; the 355-case formula-only run used 66.753. These are separate build costs and need not be incurred before running the physical build.

~~~sh
python3 -B lean.py --horizontal 246 --lean /absolute/path/to/lean
python3 -B lean.py --horizontal 245 --lean /absolute/path/to/lean
~~~

The implementation generated the preliminary 83-case and 355-case formula-only results before the final bridge check. The three measured builds together used 227.749 CPU seconds. The complete 355-case physical replay can be run on its own.
