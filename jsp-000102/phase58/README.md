# Excluding direction profile (88,85,85,85,85,85,85,85) on all 3,521 specified distance-two syndromes of the eight-cube

**yicheng qiao · 3 December 2026**

Every entry in this finite catalogue excludes a square-free 683-edge graph with direction profile A. The catalogue consists of 3,521 isometry classes of physical square-parity patterns. They come from the distance-two branch at 53 even squares, minimum directional defect nine, the 16+28 split, and repair parameters (9,2). Other parameters, distance one, and the general eight-cube remain open. The public upper bound 683 is cited from Zhou and coauthors. [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Source and version record](../phase57/sources.json)

| Disjoint cases | Count | How the exclusion is checked |
|---|---:|---|
| Incompatible directional parity | 2,961 | The direction-pair parity of actual squares and the catalogue classification are proved in Lean. |
| Row 401 | 1 | An actual graph on the cube induces a score at least one. Its maximum is zero. The canonical-chart exclusion is a Lean kernel theorem. |
| First physical SAT model, charging switch endpoints | 183 | Deterministic physical CNFs and independently checked DRAT proofs. |
| Extended model, charging corners of potential empty squares | 349 | All 349 earlier local assignments were revisited. Every strengthened formula is UNSAT. |
| Supplementary batch with the same corner charges | 26 | These 26 refutations cover rows previously handled via the four-edge transversal theorem. |
| Row 2061 with additional square parities | 1 | Its earlier local assignment violated 123 of the 277 additional physical square parities. Adding those necessary parities yields a verified refutation. |

Thus the final accounting uses 559 native DRAT exclusions and one full physical Lean proof after the 2,961 parity rejections. It is independent of the earlier four-edge transversal theorem. The native models in the last four rows apply without prescribing direction counts. The 2,961 parity rejections specifically use A. [Physical theorem for row 401](../phase57/physical/Chart401.lean) · [Model and certificate archive for 183 rows](../phase57/extension/README.md) · [349-row proof](closure/BATCH.md) · [Final 27 rows](cover27/README.md)

## What Lean checks

The profile classification in the preceding work shows that a counterexample to the proposed direction bound must have one of the three profiles A, B, C. All have eight counts at least 85; after subtracting 85 from each direction the eight nonnegative entries sum to three. The three partitions of three give exactly the stated profiles. A can be represented with its unique 88-edge direction fixed because coordinate permutations preserve all squares. [Direction theorem](../phase56/formal/DirectionProfile.lean) · [General A formula and symmetry argument](../phase56/decision-a/README.md)

`Physical58.project` proves both necessary local inequalities directly for arbitrary graphs on the physical cube and an arbitrary set of charged vertices. `Manifest58.coverage` binds the exact ordered list of packed repairs surviving the Lean parity filter to this release's manifest. `Manifest58.routes` routes any profile-A graph with the specified family match to one of those repairs. The native graph models further use actual physical-chart alignment. The complete geometric-to-refutation proof for row 401 is `Physical57.Row401.canonical_orbit_excludes`. The 559 other refutations are verified with the included C checker; the row-specific CNF generators and their extensions are independently audited native code. The full 3,521-row exclusion combines these evidence paths. [Arbitrary vertex-set projection](geometry/GeneralRoots.lean) · [Catalogue theorems](catalogue/ManifestCoverage.lean) · [Lean build and axiom output](lean-cold.json)

## Reproduction from the repository root

Use the official Lean 4.19.0 release and Python 3.11+; Linux or WSL with GCC is required for the native proof replay. The code and certificates below run offline. The four public byte ranges of the large archive are authenticated during reassembly. The historical 183-row bundle is part of the preceding release in this repository.

~~~sh
cd jsp-000102/phase58
python3 -B closure/restore_archive.py
python3 -B coverage.py
python3 -B replay_lean.py --lean /absolute/path/to/lean --receipt /tmp/q8-58-lean.json
for archive in ../phase57/extension/certificates.zip closure/corner-certificates.zip cover27/cover27.zip cover27/last2061.zip; do
  work=$(mktemp -d)
  unzip -q "$archive" -d "$work"
  python3 -B "$work/verify.py"
done
python3 -B build_paper.py --output /tmp/q8-58-paper.pdf
~~~

The 349-row discovery and initial verification used 382.01 CPU seconds. Rechecking the four disconnected certificate bundles used 50.01, 118.41, 12.73, and 1.14 CPU seconds respectively. The stage-58 clean Lean build used 232.08 CPU seconds and peaked at 2.94 GB per process. The earlier full row-401 and canonical-chart build used 403.78 CPU seconds and peaked at 4.81 GB. [349-row receipt](closure/batch-cold.json) · [Independent last-row receipt](cover27/last-isolated.json) · [Previous clean build](../phase57/lean-cold.json)

For the main problem, the general profile A formula is still UNKNOWN. The current construction trial fixed each of two 299-edge facets in turn, one from outside the earlier library, and left all 448 opposite edges and all 128 crossing edges free. All 14 bounded probes returned UNKNOWN. Profiles B and C have not entered general decision work. The next finite branches include adjacent transverse positions, or repair parameters (8,3). [Free-facet pilot](facet/README.md) · [Original A trial](../phase56/decision-a/README.md)

The project’s MIT license covers original software. The manuscript is CC BY 4.0. Included upstream software and data retain the accompanying licenses. [Manuscript terms](../phase56/MANUSCRIPT-LICENSE.md)

