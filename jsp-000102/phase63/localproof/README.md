# Horizontal capacity for a prescribed crossing mask

## The last five-dimensional mask

**For the ten-hole mask 18,575,904, the exact horizontal optimum is 106.** In two copies of $Q_5$ the missing crossing positions are 5, 9, 12, 13, 14, 16, 17, 19, 20 and 24. The 22 retained crossing edges bring the optimum total in this six-cube to 128. The lower horizontal witness has 55 edges and the upper one has 51. In axis-major order their decimal masks are 575449528643266996328350 and 1157566327613710526070517. The kernel checks all 240 coordinate squares and counts all 106 horizontal edges for this witness. [End-to-end Lean statement `MaskBridge63.sharp106`](MaskBridge63.lean)

There are 80 horizontal edge positions, with two physical variables apiece. Both crossing edges are present at the endpoints of 38 positions. Such a position admits at most one horizontal copy, and its loss indicator is true precisely when both copies are absent. At each of the other 42 positions both copies can be present, and each absent copy contributes one loss. The exact identity is
`horizontal edges + losses = 38 + 2*42 = 122`.
Thus a putative 107-edge target has at most 15 losses. The formula imposes the 160 horizontal square clauses, the 38 crossing-square constraints, the definitions of the loss indicators and the at-most-15 sequential counter. The complete DIMACS has 1,803 variables and 3,614 clauses. It uses neither a one-layer extremal bound nor a density or symmetry assumption. [Standard-library encoder](encoder107.py)

`MaskBridge63.graphToFormula` converts any actual square-free pair of horizontal layers reaching 107 to a model of this precise signed clause list. Its assignment uses the real edge bits, the missing-slot predicates and comparisons against cumulative losses. The Lean file verifies that the 1,803 decoded variable meanings turn all 3,614 concrete clauses, in order, into proved instances of square constraints, Boolean gate definitions or prefix-counter rules. The DRAT-to-LRAT replay then proves `Fixed63.Mask107.full_unsat`, which yields `MaskBridge63.max106`. This statement covers the physical graph with the specified hole mask. The finite clause-identification, proof projection and LRAT checks use Lean's `native_decide`; the axiom report includes `Lean.ofReduceBool`. A 107-edge witness for a different hole mask also extends to a complete satisfying assignment of the same encoder. [Proof and positive-control checks](mask107-replay.json) · [Lean dependency and data hashes](bridge107.json)

Glucose 4 obtained the unsplit proof after 13,357 conflicts. The gzip archive occupies 202,829 bytes. The first proof pipeline used 2.7859 CPU seconds and a separate C/Lean replay took 2.5744 CPU seconds. Building the three modules for the physical theorem additionally used 7.84375 CPU seconds. All three modules were subsequently rebuilt again from a fresh directory. From this directory, use the following Linux or WSL command with Python, GCC and Lean 4.19.0. The checked proof, the small source template and the C checker restore the complete input without any SAT-solver installation.

```sh
python3 -B bridge107.py --lean /absolute/path/to/lean
```

Pass `--export /empty/directory` to retain the three compiled Lean modules, the signed formula, full LRAT, compact core, variable meanings and rule list. The full DIMACS SHA-256 is `5a369258fd680ea63a9060ca10c7565e018ac4eb1e253bd9c79c6f37eaca6b18`. The compressed DRAT digest is `e367bd9586f8a1e0db8cf6e7fa40375ce5b2618a0604914f68d1fb606be18ed6`. The optional `pilot107.py` permits bounded discovery experiments with PySAT; formal replay uses the version-independent encoder.

Every one of the 22 three-dimensional hole classes and the 402 four-dimensional hole classes reproduced the exact horizontal edge capacity reported by the stage-63 transfer solver. These are two horizontal copies of $Q_d$ glued into $Q_{d+1}$. A bit of the hole mask specifies a missing crossing edge. The optimization counts only horizontal edges; the full graph has a further $2^d-|H|$ crossing edges. The two optimization methods in this directory use no SAT oracle and no previously known extremal values. [Complete capacities, distinct witnesses and audit counts](replay.json)

## Exact optimization

For an edge $e=xy$ of the base cube, call $e$ active if neither $x$ nor $y$ is a hole. Selecting both horizontal copies of an active edge completes a square. Together with the squares inside each layer, these are all squares of the glued cube.

Start with any feasible pair of horizontal masks. Extend the lower one to any inclusion-maximal square-free graph $A$. For every newly added active lower edge whose upper copy is present, delete the upper copy. Every such deletion is paired with a distinct addition. Both layers remain square-free, all crossing squares remain avoided, and the number of retained horizontal edges can only increase. Thus some optimum has an inclusion-maximal lower layer.

The first C++ program constructs those maximal layers from the complete edge set. On encountering a full square it branches on its first omitted edge in a fixed ordering, reserving all earlier edges of that square as present. These branches partition the possible completions. Once no full square remains, the program retains the graph exactly when every omitted edge would complete a square if restored. Extending this leaf by further omissions could produce no inclusion-maximal graph. The output has 74 maximal labelled masks for $Q_3$ and 140,088 for $Q_4$. The latter distribution, at edge counts 18, 19, 20, 21, 22 and 24, is 144, 17,664, 72,192, 44,736, 5,344 and 8 respectively. [Maximal-layer enumerator](maxima.cpp)

For fixed $A$, remove from the upper candidate set the active edges belonging to $A$. The squares that are still full form a set $F$. The necessary number of additional deletions is the minimum number $t(F)$ of edges hitting every member of $F$. For any chosen square $f\in F$, every hitting set contains some $e\in f$. Removing that edge reduces the hitting problem to the squares not containing $e$. Conversely each hitting set for the residual squares extends by $e$. Thus $t(\varnothing)=0$ and $t(F)=1+\min_{e\in f}t(\{s\in F:e\notin s\})$. Memoizing by the surviving square set computes the exact cost and recovers an optimal upper mask. The bounds used to skip lower layers already dominated by the current optimum are just their number of remaining upper candidates and the maximum one-layer size in the freshly computed catalogue.

The Python verifier computes every orbit using all translations and coordinate permutations. For each optimum it checks the witness exported by the transfer solver (axis-major edge order) and the separately produced optimal witness (lower-endpoint-major edge order). It checks the edge sum and every square of the full physical $Q_4$ or $Q_5$ by finding the two common neighbours of each opposite pair.

## A second enumeration

The second C++ program generates all 2,902 square-free horizontal masks of $Q_3$, including non-maximal masks, and checks all 22 bounds by direct pair comparisons. In $Q_4$ the squares in planes $(0,1)$ and $(2,3)$ partition all 32 edges into eight squares. At most three edges can be retained in each. Enumerating independently the 15 proper subsets of each block, pruning when the requested lower size cannot be reached and checking all other squares, yields exactly 7,752 legal labelled masks with at least 22 edges. Any pair exceeding a bound of at least 45 has at least 22 edges in each layer, since each layer has at most 24. The direct pair check therefore completely verifies all 286 capacities at least 45, using only the physical witnesses for their lower bounds. It tests 782,424 unordered candidate pairs across $d=3$ and 3,180,356 across these $d=4$ cases. The other 116 four-dimensional bounds have the first exhaustive dynamic program and the original transfer computation. [Direct independent pair check](direct.cpp)

## Formalization and replay

`LocalCaps63.physicalCriterion` proves for arbitrary finite horizontal edge and face lists with assigned endpoints that the uniform upper bound on the glued physical graph is equivalent to the bound restricted to maximal lower masks and compatible upper masks. The module proves the existence of the maximal extension and the monotonicity of the horizontal edge sum under this operation. `LocalCaps63.deleteCriterion` proves that feasible deletions hit exactly the initially full faces. `LocalCaps63.coverRecurrence` proves both implications of the budget recurrence at any chosen remaining face. The input face lists and numerical evaluation of the 424 capacities are native enumerations. The general theorems use the Lean 4.19.0 kernel and `Std`. [Lean source](LocalCaps63.lean)

The stronger theorem `LocalCaps63.maximalVectors` permits any coordinatewise nondecreasing objective, including a nonnegative price on each individual horizontal slot. Every feasible multiplicity vector is dominated by one obtained from two inclusion-maximal masks; every such upper vector is attained. Its value on an edge is one copy in the union plus another copy for common edges that are inactive.

From this directory run:

```sh
python3 -B replay.py
lean -j1 -DwarningAsError=true LocalCaps63.lean
```

Python 3.10+ and a C++20 compiler named `g++` suffice for the numeric replay. The only input data are `../transfer/d3.json` and `../transfer/d4.json`, pinned by SHA-256 in the receipt. GCC 13.3.0 handled all 424 capacities and physical witness checks, including the direct pair checks, in 0.40 CPU seconds after compilation.

