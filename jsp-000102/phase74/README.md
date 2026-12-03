# The (51,37) facet exclusion in eight-cube profile (88,85⁷)

**yicheng qiao · 3 December 2026** · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Sources and access time](sources.json)

A facet normal to an 85-edge direction that contains 51 of the 88 heavy edges must contain at least 38 edges in **each** other internal direction. The five outstanding cases at 37 from [phase73](../phase73/) have now been excluded by native enumeration. Lean proves the implication from explicit finite hypotheses and checks the 335 concrete records used at the end of several searches. **The full A profile, the minimum-column conjecture, and 682 versus 683 remain open.**

There is also a Lean reduction that applies regardless of the direction distribution if every column has at least 65 edges. Given a choice of parity per column, one can preserve the counts and insist that every missing edge of the chosen parity has at least two blocking squares. The parity is measured at the endpoint with direction bit zero. A graph can change isomorphism class in this reduction. Apply universal facet inequalities to the output graph. Do not use it to preserve arbitrary signed face counts.

## Proof and evidence

| Paper | Lean name | What remains external |
| --- | --- | --- |
| 1 | Profile74.excludes37 | Profile74.Finite, containing five Three74.pair statements and Three74.Previous |
| 2 | Block74.canonical | No census or extremal bound |
| 3 | Tickets74.excludes | No census input for the 335 explicit records |
| Both reductions | Profile74.existsIff | Same finite premises as Theorem 1 |
| All 683-edge graphs | General74.exact683 | Quarter69.UpperInputs, using the bound 132 in dimension six |

[Three74.lean](Three74.lean) states the exact native obligations for partial graphs. [Profile74.lean](Profile74.lean) and [Two74.lean](Two74.lean) assemble them. The proof of the full facet exclusion is a computer-assisted argument. Lean checks the transfers, geometry, numerical deductions and residual certificates. The censuses, isometry transport, grouping, pruning and bulk matching runs have no complete Lean reflection. The principal axiom lists are [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]. The explicit hypotheses are additional. See the per-source #print axioms entries in [lean-clean.json](lean-clean.json).

| Ordinary total | Prism counts | Coverage and replay |
| --- | --- | --- |
| 247 | 103 + 107 | [near129](near129/), [direct](direct/) |
| 247 | 104 + 106 | [equality](equality/), [direct](direct/) |
| 246 | 103 + 106 | [both](both/) |
| 246 | 102 + 107 | [lift128](lift128/) for augmentable lower prisms and [marked128](marked128/) for the rest |
| 246 | 104 + 105 | [high130](high130/), [additional audits](direct/HIGH130.md) |

The five marked lists of sizes 129 through 132 have an independent physical reconstruction. The general far atlases still use the upstream classifications. Two independent implementations agree on both intermediate pass counts for each of 8,511,031 rows at 102 + 107. For 104 + 105 all nine streams agreed byte for byte under a second near filter. The two far scans share the bank, the batching driver and the near inputs. The independent ordered-bank check uses opposite parity and the opposite spectral ordering. It checks all retained pairs individually and computes the required cardinality using orbit sizes. Both far scans ultimately needed stronger near constraints on the same eight cores. Recovering all 55 original supersets closes these exceptions.

[Constructive searches](adjacent/) allow star changes around many centres in two independently selected seven-faces from [three seeds](walk/). The allowed centres have at most one close pair per face. All relative placements and all join sets are covered. This restricted family attains 682. The general construction search remains open.

## Clean reproduction

Use the entire tagged repository. Run from jsp-000102/phase74. The first check verifies SHA-256 locks and ties output streams to inputs. It does not repeat a solver search. The two Lean commands build in the same initially absent scratch directory. Set LEAN to the absolute path to the Lean 4.19.0 executable. No downloaded olean from this project is required.

~~~sh
python3 -B verify74.py
python3 -B low/cert.py
python3 -B clean74.py /tmp/new74 --lean "$LEAN" --receipt /tmp/build74.json
python3 -B last74.py /tmp/new74 --lean "$LEAN" --receipt /tmp/build74.json
python3 -B build_paper.py --output /tmp/paper74.pdf
~~~

For native scripts use Linux/WSL, Python 3.12, g++ with C++20, and the pinned packages in requirements.txt. Install them in an isolated environment. The following checks include the 682-edge positive control, the negative controls, the phase53 ledger, Q3 and Q4 experiments, and the star search. The two model scripts emit DIMACS and verify the archived hashes. Pass --record in a scratch checkout to repeat bounded trials. All six trials returned UNKNOWN. The exact 51 trigger in decision.py applies regardless of any prior bound on the heavy count. The sole axis ordering fixes the 88-edge axis to 0 by coordinate permutation. No extra lex leader or odd-square restriction is imposed.

~~~sh
python3 -B check74.py /tmp/checks74.json
python3 -B canonical.py --emit /tmp/new-base74
python3 -B decision.py --emit /tmp/new-gated74
~~~

## Intensive replay

Rebuild each input stream following its linked directory. To run the primary terminals, keep the generated files in the indicated scratch locations. The commands assume CUDA headers and the driver library are installed. Use the toolkit's include directory for CUDA_INC. On Linux adjust the driver library path. All commands without --record compare with locked receipts. Increase timeouts if needed. The programs use little-endian words and 64-bit Linux long integers.

~~~sh
for name in far low; do
    out=/tmp/${name}74
    python3 -B "$name/build.py" "$out"
    nvcc --std=c++17 -arch=compute_86 -ptx "$out/filter.cu" -o "$out/f.ptx"
    g++ -std=c++20 -O3 -march=native -DGPU -I"$CUDA_INC" "$out/scan.cpp" -L/usr/lib/wsl/lib -lcuda -o "$out/scan"
done
python3 -B far/run.py /tmp/far74 /tmp/near129/join3.txt tri129 --time 1600
python3 -B far/run.py /tmp/far74 /tmp/near129/keep1.txt keep129 --time 1600
python3 -B far/run.py /tmp/far74 /tmp/left74-core left74 --time 1600
python3 -B far/tails.py /tmp/left74-exact /tmp/left74-core /tmp/far74
python3 -B far/run.py /tmp/far74 /tmp/far74/rest fix
python3 -B low/run.py /tmp/low74 /tmp/g74d12 both --time 1600
python3 -B low/run.py /tmp/low74 /tmp/lift74 lift --time 1600
for k in $(seq 1 8); do
    python3 -B low/run.py /tmp/low74 "/tmp/mk128/c$k-13" "c$k" --time 1600
done
for key in both lift c1 c2 c3 c4 c5 c6 c7 c8; do
    python3 -B low/retry.py /tmp/low74 "$key"
done
python3 -B low/compare.py /tmp/low74
python3 -B low/bank.py /tmp/low74 /tmp/high130
~~~

The largest runs were performed individually. We did not execute this entire sequence from one clean checkout. The intermediate streams are regenerated locally. The [verification log](checks.json) covers the smaller integration tests. The CPU and GPU paths can have very different runtimes. The physical residual checks need only Lean and the included source.

## Measured resources and open work

| Component | Host CPU seconds |
| --- | ---: |
| 145 Lean modules from source, including 335 explicit residuals | 1,272.97 |
| First two primary far scans with recovery | 1,305.07 |
| Balanced primary scans before the 104 + 105 branch | 702.53 |
| 104 + 105 main computation and two repeats | 518.24 |
| Reconstruction and membership check of nine sparse banks | 12.74 |
| Six bounded SAT pilots including controls | 20.58 |

These component figures exclude earlier atlases, several other census runs, pilots, recompilations and ancillary comparisons. The separate marked128 report accounts for about 1,496 additional CPU seconds. Maximum per-module host RSS in the Lean log is 4,768,044 KiB. The 104 + 105 main run used up to 1,449,428 KiB of host memory. Local GPU acceleration was used. Peak device memory and total wall time across concurrent jobs were not measured. Tickets74.lean occupies 360,853 bytes. No full-A refutation or 683-edge witness is supplied. The [published upper bound](https://arxiv.org/abs/2611.27284v2) has not been imported as a closed Lean result. A next target is the equality case of 38 on a 51-heavy facet. A graph with all heavy facets smaller than 51 needs a different argument.
