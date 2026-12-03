# Matching exclusion for 246 ordinary edges

Every row in the three near-side streams is impossible in a square-free eight-cube of profile (88,85,85,85,85,85,85,85). With the earlier exclusions of higher and extendible near sides, and the external completeness argument for the three streams, this rules out a side with twelve missing heavy edges. The original existence problem and the remaining A-profile cases stay open.

## Physical coverage

Each line gives 19 decimal integers. First comes the 64-bit mask of the 12 missing heavy sites. Then come six 32-bit direction words on each ordinary sheet. Slot indices are formed by deleting the direction bit from either endpoint. Last come the six column counts on the near side, with sum 246. If the sheet words give only required edges, the proof covers all completions to those counts. Extra ordinary edges only add constraints on the unknown joining sites.

The far side has 264 ordinary edges. The two sheets must both attain the six-cube maximum 132. From the 122 isometry classes in `phase64/census/atlas132.json.gz`, construct the complete set of 3,375,360 labelled sheets. Use all permutations and translations and verify each orbit size. Partition these sheets by their 281 distinct ordered spectra. For each near side take all ordered pairs of spectra summing coordinatewise to 85 minus its six column counts.

For sheet i let mᵢ be the maximum matching size of the common near and far graph. A joining set is independent there. The two sets of joins must have total size 85, so m₀+m₁≤43. For any thresholds k₀+k₁=42 at least one of the two matchings is at or below its threshold. Enumerate both such lists. If one is nonempty, scan the other spectrum again up to 43 minus the first list's minimum, retaining only sizes above its previous threshold. This includes every feasible pair. A fast preliminary rejection uses matchings obtained by processing whole directions greedily. Only pair lists of complementary spectrum, and test m₀+m₁≤43.

The 36 far heavy sites must be independent in the common far graph. First use a matching there to rule out size 36 if possible. Then apply the [joint bound](../repeat/README.md) using sites W selected in the near heavy direction and unmatched on both ordinary sheets. With r the size of a matching of the common far graph outside W, a necessary inequality is

```
m₀ + m₁ + |W| + r ≤ 71.
```

Each matching edge charges one omitted site in its respective joining set. Each site in W charges another omission from at least one of the three joining sets. These charges are disjoint. There can be only 192−85−36=71 omissions.

## Two implementations

The primary scan uses odd endpoints, drops bit 5, and takes thresholds 21/21. The alternative uses even endpoints, drops bit 0, applies the permutation followed by all even and odd translations, and tries 20/22, with 20 assigned to the larger bucket. It builds a lookup over the Cartesian product of all 281 spectra. It uses a different augmentation order, different GPU greedy matchings, and the joint bound in the form above. The implementations share the input streams, six-cube representatives and GPU scheduling in `gpu.hpp`. Both take the Cartesian product of the retained placements on the CPU.

| Stream | Rows | Pairs fitting 85 joins | Also fitting 36 far heavy sites |
|---|---:|---:|---:|
| small | 728,288 | 246,224,024 | 46,071,876 |
| dom | 41,583 | 1,171,899 | 311,446 |
| exact | 24,401 | 163,436 | 41,836 |
| Total | 794,272 | 247,559,359 | 46,425,158 |

These comparable counts agree on every row. The bounds refer to the individual independence conditions at this stage. A pair counted in the last column need not satisfy the joint square constraint. Counts include repetitions across trials.

The primary packing left three pairs in small rows 650718 and 650719, both ruled out by the alternative packing in the original orientation. The alternative packing left 225 pairs in 136 other rows. Translating the near side by XOR 63 settled 134 whole rows. Row 698077 used XOR 31 and row 698137 used XOR 57. Translation leaves the quota vectors and the set of all far placements invariant, while it can change the unmatched sites of the chosen matchings. The translated checks reran the entire affected rows on the CPU. No row remains unsettled.

The three `*.bin.gz` files contain one little-endian triplet of unsigned 32-bit integers per row in stream order. Entries are the two comparable counts and the number left open by the alternative packing **before translation**. `small.json` lists each successful translated retry as [row, fit85, fit36, translation]. The original oriented sheet words for both sets of exceptions are in `tails.json.gz`. The default ledger check does not recompute the full matchings. This computation supplies external evidence for the coverage assumption in the graph theorem. Catalogue completeness and the enumerated placements are outside Lean.

## Reproduction

Use Linux or WSL, Python 3.11+ and g++ with C++20. From this directory the following read-only commands verify the sealed counts and rerun both sets of exceptions in full on the CPU.

```sh
python3 -B compare.py
python3 -B tails.py
```

For every row, regenerate the streams and run the primary and alternative computations in a fresh scratch directory. Both programs check deterministic hashes. Adjust the CUDA architecture and include path for your installation.

```sh
tmp=$(mktemp -d)
inc=/usr/local/cuda/include
for k in small dom exact; do
  python3 -B ../colors/fill.py "$k" --export "$tmp/$k-all"
done
nvcc -std=c++17 -ptx -arch=compute_86 filter.cu -o "$tmp/prune.ptx"
nvcc -std=c++17 -ptx -arch=compute_86 lower.cu -o "$tmp/other.ptx"
python3 -B primary.py "$tmp" --full --ptx "$tmp/prune.ptx" --include "$inc"
for k in small dom exact; do
  python3 -B compare.py "$k" --input "$tmp/$k-all" --against "$tmp/$k.out" \
     --ptx "$tmp/other.ptx" --include "$inc"
done
python3 -B tails.py --input "$tmp/small-all"
```

On the recorded machine Windows NVRTC built the kernels using `python ../mixed/ptx.py OUT.ptx ../bulk/filter.cu` and the analogous command for `lower.cu`. Omitting `--ptx` selects a much slower CPU-only scan. Increase `compare.py --time` for such use. The CPU-only route was tested on samples and exception rows. For a separate fixed 5,000-row microbenchmark, `python3 -B test.py` replays 64 samples by two CPU methods and checks the archived sample summary. Add `--full --ptx ...` for all 5,000.

## Cost

The 5,000-row primary sample took 2.375 elapsed seconds in the scoring loop (about 2,106 rows/s). The three full primary scans took 455.840 CPU seconds and 455.700 summed elapsed seconds, excluding setup. The alternative dom and exact runs with compilation, atlas expansion and comparison took 5.396 and 3.828 CPU seconds. Its largest scan took about 496.26 CPU and 496.44 elapsed seconds, with 329,912 KiB peak child memory, sampled via Linux procfs. The first receipt wrapper required initial open counts to agree and stopped after the completed scan. Rechecking the entire saved output with the corrected comparison and running the translated CPU tests took 26.164 CPU and 26.783 elapsed seconds. The separate CPU replay cost is in `tails.json.gz`. These are component costs. They exclude input generation and do not measure GPU energy or GPU core time.

