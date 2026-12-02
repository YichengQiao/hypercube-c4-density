# All remaining A-compatible rows of the finite ledger

**All 349 raw/corner CNFs are unsatisfiable.** Every proof passed the independent C checker. The searches produced no local SAT model and no UNKNOWN result. The smallest and largest conflict counts were 2,951 and 10,328. The 349 proofs occupy 389,009,832 uncompressed bytes. The complete offline archive occupies 91,999,893 bytes and has SHA-256 `62ea0232534c801a197e6a352d290dcf6ea2bd5e3aba939cbc8a05417cdf5c3f`. Its manifest SHA-256 is `642d69e074de2298f6b9e61bacf27554fae852b3e0e78fad7ae49a2baa453c32`.

**Catalogue consequence.** No 683-edge square-free graph with direction counts $(88,85,85,85,85,85,85,85)$ up to permutation matches any of the 3,521 catalogued syndromes. The disjoint partition is:

| Rows | Evidence |
|---:|---|
| 2,961 | The phase-56 [Lean direction-parity theorem](../../phase56/profile/BatchCatalogue.lean) excludes profile A for these rows. Other direction profiles remain possible under this theorem. |
| 27 | The stage-57 [physical cover certificates](../../phase57/cover/README.md) and the separately audited four-edge transversal theorem exclude any such dense square-free graph in these orbits. |
| 1 | The [physical row-401 theorem and coordinate chart](../../phase57/physical/Chart401.lean) exclude that orbit without a direction-count assumption. |
| 183 | The stage-57 endpoint-only CNF refutations exclude the corresponding physical orbits without a direction-count assumption. |
| 349 | This batch excludes the other physical orbits admitted by the A-parity sieve without a direction-count assumption. |

All 560 rows that pass the A-parity sieve are therefore excluded at any direction profile by the combined proofs. For the full 3,521-row result the profile-A qualification is essential. The native enumeration of the geometric ledger, paper graph-to-CNF derivations, native DRAT checks and the earlier transversal theorem remain distinct dependencies. This is a mixed proof, not an end-to-end Lean theorem for all 3,521 rows.

The input is the set of 349 locally satisfiable rows of the [stage-57 raw endpoint model](../../phase57/extension/README.md). An original row is a physical 15-edge switch support in an eight-cube. Its even-square set has 53 members. This particular 3,521-row catalogue is the difference between two geometric catalogues in the minimum-direction-nine, $16+28$ horizontal split, lower/upper facet repair sizes $(4,9)$ and vertical-pair distance-two case. Its construction and exclusion of overlapping catalogues have their own finite replays. [Catalogue provenance](../../phase56/ledger/README.md)

Every formula in this test has raw physical edge variables, an unrestricted switch role, the original touched-square parity clauses, no additional closed-face clauses, and the two degree charges evaluated at switch endpoints and possible empty-face corners. The only change relative to the stage-57 endpoint formula is the charged vertex set. A dense square-free graph of the prescribed syndrome would extend to a satisfying formula assignment, regardless of its directional counts. The derivation and the status meanings are recorded in the [physical argument](SCOPE.md).

For audit, the standalone verifier regenerates each CNF from its actual switch word. It compares the clause count, variable count and SHA-256 with the manifest. Each refutation is then checked by an independent build of the supplied C checker. The verifier regenerates all 532 physical canonical signatures (the 349 rows here and the preceding 183 refutations) and checks that they are pairwise different. It checks the original stage-57 parent manifest SHA and the eight pilot results separately. The upstream [560-orbit check](../../phase57/extension/intersections.json) covers disjointness from the other 27 and one. The current pack includes the stage-57 numerical manifest; the preceding 183 DRAT proofs remain in the [stage-57 archive](../../phase57/extension/certificates.zip).

As a sign and rounding control, the verifier reconstructs the 543-edge square-free physical graph of row 8, rechecks its complete 53-face syndrome and all 1,792 faces, independently prices its two inequalities at the enlarged vertex set, and tests the actual Boolean formula at the largest threshold its edge assignment can pass and at the next integer. Thus the front end has a physical satisfying example and a one-unit failure example even if a target of 683 is unreachable.

To reproduce the complete result offline, first run `python3 -B closure/restore_archive.py` from the phase58 directory in a public checkout to reassemble the archive. Then unpack the resulting `closure/corner-certificates.zip` in an empty folder and run `python3 -B verify.py` on Linux or WSL. The only external build dependency is GCC. The project-tree alternative additionally checks every packaged source file and the outer archive checksum:

```sh
python3 -B batch.py --receipt my-cold.json
```

The [full manifest](corner-manifest.json) includes the exact processed and unprocessed row lists, every outcome, every proof digest, and a physical assignment for each locally satisfiable case. The [discovery receipt](batch-discovery.json) records the serial search cost by batch. The [isolated cold receipt](batch-cold.json) records verification results and the fixed-graph threshold control.

Discovery and the first per-instance C verification took 382.010 CPU seconds, 393.136 wall seconds and 108,680 KiB peak memory, with the first eight proofs reused from the earlier pilot. The 349 recorded solver jobs together used 256.967 CPU seconds including proof serialization/compression. Each formula charges between 72 and 81 vertices.

The isolated cold replay passed for all 349 formulas and proofs. It used 118.411 CPU seconds and 119.298 wall seconds, with peak RSS of 112,052 KiB. Including the outer archive, source-byte checks and extraction gives 118.732 CPU seconds and 121.445 wall seconds. The direct square enumeration also reconstructed every four-physical-literal clause of every CNF. For the fixed 543-edge graph, the formula accepts target 630 and rejects target 631, precisely matching the degree and face calculation.
