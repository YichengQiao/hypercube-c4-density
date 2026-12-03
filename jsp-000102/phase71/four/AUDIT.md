# Independent far-side audit and Lean formula checks

## Far-side coverage

Run `python3 -B farcheck.py` with the same local inputs as replay.py. This additional check uses farcheck.cpp, independently of phase70/adj/filter.cpp and base.h. It traverses the physical endpoints of each atlas graph, forms its cuts and develops relative five-cube isometries. It checks containment in the original 6,676-record input by **all 24 fields**, including the two join words. The two methods share the 131/132 atlas, the capacities and the chart normalization.

AC contains 264 ordinary edges. Each heavy sheet therefore lies in the 132 atlas. It has six possible cut coordinates and two signs. The two five-cube sheets of C have c edges in total, as well as 23 heavy edges in the whole room. When c≥108, C has 131 or 132 edges and can itself be normalized first. The heavy coordinate can be any 23-edge column in its atlas description. Its sign can be fixed by a global interchange of heavy sheets. The two ordinary sheets are then extended to AC independently through every signed split and five-cube alignment. When c≤107, the normalization instead fixes the first AC sheet. The second sheet is developed by all 3,840 alignments. Exchange of heavy layers permits ordering the two signed template indices, including equality. This covers both chambers without assuming extremality of a low C.

The AC join count is at most 46 since the opposite join count is at least 39. For each common ordinary column, the C quota is at most 16+9 by the single-slot bound. The BD quota is at most 32+12 and at least 246−208. The latter follows for every column by splitting along it and maximizing the sum of the two ordinary room bounds over cuts whose hole counts sum to twelve.

In the original low-room search, C holes must cover the edges of the common C graph. At a nonisolated site choose a hole or force all its neighbors to be holes. If r holes remain unassigned, at most r further sites of A can be released from the forbidden doubly joined sites. An independent set of at least 13−r is therefore necessary on the presently unblocked sites. The original terminal allows every undecided site to be released. This relaxation may retain an infeasible record.

The audit instead includes or excludes each **selected** heavy site, dropping neighbors on inclusion and using disjoint edges to upper-bound the free independent set. Each inclusion on a doubly joined site removes the same site from A. At 23 selected sites in C it requires thirteen independent sites in A. The high branch already fixes C's 23 selections. Results in farcheck.json.gz:

| Stage | Raw records |
|---|---:|
| Low placements reaching the count threshold | 19,933,440 |
| Quotas satisfied | 17,881,856 |
| C alone permits 23 heavy edges | 5,991 |
| Both rooms simultaneously feasible | 3,805 |
| High placements simultaneously feasible | 2,840 |

Every one is present in the original table. Its low branch contains 3,836 records. Removing duplicates across both branches gives 5,630 exact records and 5,655 records in the original table. Thus 25 distinct extra records are allowed by the original relaxation. This audit took 4.487 CPU seconds, including compilation. It does not prove the upstream atlas complete.

## Optional Lean 4.19.0 checks

Use the Linux/WSL replay environment and Lean at commit 6caaee842e94. In addition to the main inputs, retain phase61/shore/compact.py and phase68/h11sat/{Check68.lean,compile.py}. In WSL, an absolute path to a Windows lean.exe also works when python.exe is on PATH.

```sh
python3 -B lean.py --lean /path/to/lean
for i in 16 53 351 2572; do
    python3 -B lean.py --lean /path/to/lean --start "$i"
done
```

The default checks the first and last formula of each family. The extra four choices all have nonempty blocked lists. They include index 53 with the largest archived DRAT by uncompressed text length. All **twelve** formulas passed. The five runs used 18.889 CPU seconds, including separate setup and compilation of the base module in each run. Peak Lean working set was 729,692 KiB. Receipts lean-*.json.gz include the complete DIMACS SHA-256, digests of the generated Lean inputs, module sources, timings and axiom lists.

| Inclusive indices | Complete formulas |
|---:|---|
| 0–47 | 39, full BD projection blocked |
| 48–834 | 41, full BD projection blocked |
| 835–2765 | 40, B projection blocked |
| 2766–2785 | 40, terminal join relaxation |

Choose any contiguous range with `--start N --count M`, or request the whole list with `--full`. Default batch size is eight. Each batch's temporary files are discarded before building the next. In the sample, compiling the eight-formula batch itself took 1.516 CPU seconds. At that rate 349 batches would use about 529 CPU seconds for Lean modules, before DRAT conversion, input reconstruction and process overhead. As a planning allowance use 12–25 local CPU minutes and about 1–2 GiB of available memory. These estimates are not bounds. These local receipts cover only the twelve samples. Any stage-wide Lean replay is reported separately.

The generator checks each complete DIMACS digest against its archived record, converts DRAT to LRAT, and projects to the clauses needed for the contradiction. The generated theorem `Four71BatchN.impossible`, where N is the first index of the batch, applies to the **full** formula of each member. `Holes68.checked` checks the declared clause indices and the LRAT proof. `Holes68.fullUnsat` lifts the contradiction to the full clause list. The computed check uses `native_decide` and depends on `Lean.ofReduceBool` as well as the standard axioms. This verifies a propositional refutation. The geometric reductions and the graph-to-formula encoding remain mathematical and native-code obligations. Only the twenty terminal formulas omit projection blocks.

