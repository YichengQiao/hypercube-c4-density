# Independent audit of the twelve-hole extensions

Under the catalogue hypotheses of this phase, an A-profile graph with a twelve-hole side must have exactly 246 ordinary edges on that side. With the heavy edges fixed, it cannot gain even one ordinary edge while staying square-free. This leaves near sides already maximal at 246 and graphs with no twelve-hole side open. The evidence here is a native finite computation.

## Coverage

Use the common 64 addresses of the six ordinary axes. On the near side the two ordinary graphs are N0,N1 and the selected heavy sites H have size 52. On the far side the corresponding graphs are F0,F1 and the selected heavy sites Y must have size 36. There must be 85 crossing edges on the remaining light axis, at sites X0,X1 in the two sheets.

For each ordinary axis the near and far counts sum to 85. The six ordinary totals therefore sum to 510. The external Q6 upper bound of 132 gives a near total of at least 246. The near maximum 248 and the 74 maximal-size charts come from phase69/near248. The 345 charts of size 247 that cannot gain an ordinary edge come from ../p247. The Q6 representatives come from phase64/census (131,132), ../mixed and ../min21 (all 130 spectra relevant to these near charts). Completeness of these input catalogues is an upstream dependency.

| Near ordinary total | Audited family | Far ordinary layers | Minimum joins d |
|---|---|---|---:|
| 248 | same | 131 + 131 | 85 |
| 248 | 18, 19, 20, 21 by minimum column of the 130 layer | 132 + 130 | 85 |
| 247 | single, maximal | 132 + 131 | 85 |
| 247 | parent, restored to 248 | 132 + 131 | 84 |
| 246 | one, restored to a maximal 247 | 132 + 132 | 84 |
| 246 | two, restored to 248 | 132 + 132 | 83 |

Here maximal means that adding any one ordinary edge would create a square. In the restored cases, each added near edge creates at most one new square with the crossing axis, removable by dropping one join. The restored near chart itself is square-free. The far quotas are increased by the restored direction multiplicities relative to the complements of the restored near counts. All six single directions and all 21 unordered pairs with repetition are allowed. The larger far layer is tried on each sheet when sizes differ.

## An obstruction from three matchings

The sets X0, X1 and Y must be independent in the common edge graphs N0∩F0, N1∩F1 and F0∩F1 respectively. Also H∩X0∩X1∩Y must be empty. Fix a matching in each of the first two common graphs, of sizes m0,m1, and let U0,U1 be their sets of unmatched sites. Put

```
s = 128 - d - m0 - m1
W = H ∩ U0 ∩ U1.
```

A join set omits at least one site per matched edge. This leaves at most s omissions among unmatched sites in the two sheets combined. Every selected far heavy site in W consumes one such omission. For any matching of size r in the common far graph induced outside W,

```
|Y| ≤ s + 64 - |W| - r.
```

Discard negative s first, then pairs with a full common far matching larger than 28. The last display gives at most 35 for **every** remaining pair. There is no branch on individual forced sites.

## Implementation and measurements

Each edge is indexed by its odd endpoint and the low five bits of that endpoint. Each of the 46,080 signed coordinate permutations acts on the physical endpoints. The minimum possible matching size for a far spectrum on sheet 0 bounds the matching budget on sheet 1. Retain all fitting sheet-1 placements, use their actual minimum to bound sheet 0, and pair every retained sheet-0 placement with every retained sheet-1 placement of complementary spectrum. Sets remove identical edge words. A preliminary greedy matching can reject only by exceeding a budget. The remaining tests use augmenting paths. All upper bounds on independent sets here are valid for any genuine matching.

This audit implements its own physical coordinate changes, matching and joint obstruction. The GPU-assisted runs used an alternate greedy kernel. They share the CUDA driver, its scheduling, and the source catalogue readers with the primary program. CPU-only runs bypass that driver. This directory supplies no Lean theorem and does not independently rederive the input catalogues.

All 5,868 rows agree with the primary search on its comparable counts. There are 15,888,937,007 pairs after the separate sheet screens, 166,415,719 after their combined budget, and 45,849,626 after also checking the full common far graph. None passes the final inequality. These counts include repeated charts across trials. The eleven measured batches used 628.428 host CPU seconds and 666.815 summed wall seconds, with peak child RSS 331,584 KiB. GPU activity is included in elapsed time. CPU time excludes GPU execution, catalogue generation, pilots and separate control runs. The per-family ledger, source digests (LF normalized), compressed receipt digests and uncompressed atlas digests are in `summary.json`.

## Reproduction

From this directory under Linux or WSL, use Python 3.10+ and g++ with C++20. The quick command checks all saved rows against both ledgers and runs the physical controls. It checks a push/pull test at every signed change of coordinates and exhausts all 4,096 subgraphs of Q3 with all 256 allowed-site sets, comparing the matching bound and unmatched-site allowance with independent set enumeration.

```sh
python3 -B replay.py
```

For a new full search, prepare the atlas files separately if unavailable. This costs more than checking the ledger.

```sh
data=$(mktemp -d)
for n in 18 19 20; do
  python3 -B ../mixed/roots.py --stride 1 --lo "$n" --hi "$n" --output "$data/raw$n.gz"
  python3 -B ../mixed/canon.py "$data/raw$n.gz" "$data/v$n.gz"
done
python3 -B ../min21/build.py --output "$data/v21.gz"
```

With a compatible local NVIDIA GPU and CUDA toolkit, compile the audit kernel and run the scans. Use your own CUDA include path. The runner builds C++ in a temporary directory and compares deterministic results with the saved rows.

```sh
nvcc -std=c++17 -arch=compute_86 -ptx kernel.cu -o "$data/repeat.ptx"
python3 -B replay.py --full --data "$data" --ptx "$data/repeat.ptx" --include /usr/local/cuda/include
```

The recorded Windows/WSL runs used Windows NVRTC via `python ../mixed/ptx.py OUT.ptx ../repeat/kernel.cu`. The stored PTX hashes identify that build. The three families same, one and two use only the CPU. For a CPU-only replay of all families, use `python3 -B replay.py --full --cpu --data "$data" --time 86400`. This variant can take much longer and was not timed in full. The timeout applies to each search subprocess in seconds. To check one chart use, for example, `python3 -B run.py single --cpu --start 0 --stop 1`.

