# Complete minimum-21 census on the six-cube

For 130 selected edges with minimum column 21, subtracting 21 from each of the six counts leaves a partition of four. This gives exactly five sorted spectra. The first three in [phase72/min21](../../phase72/min21/README.md) give 228,892 classes. The two additional spectra give 153,329 classes.

| Additional spectrum | Classes | Labelled graphs |
|---|---:|---:|
|21,21,21,21,22,24|6,912|315,118,080|
|21,21,21,22,22,23|146,417|6,728,463,360|

Together the five spectra give **382,221 classes and 17,526,150,144 labelled graphs**. This calculation counts all square-free six-cubes in this degree range without a constraint from any particular eight-cube. Cases with smaller minimum column require a separate computation.

Apply the same [rooted coverage](../../phase72/min21/README.md) on a minimum axis. The remaining 109 edges have to split as 53+56 or 54+55. The only change made by `gen.py` to the earlier generators is the spectrum test. Canonicalization under all isometries gives a strictly sorted merged array. For both new spectra we check separately, for every representative, that the number of output lines from each split equals the number predicted by physical restrictions and orbit multiplicities. The final audit of all five spectra checks every coordinate square and the aggregate frequency of each representative. These are native enumerations and checks. They use the earlier complete five-cube inputs, orbit algorithm and mass identity.

From this directory with Linux or WSL, Python 3.11+ and g++ with C++20 and BMI2, run

```sh
tmp=$(mktemp -d)
python3 -B ../../phase72/min21/build.py --output "$tmp/v21.gz"
python3 -B gen.py "$tmp" 53
python3 -B gen.py "$tmp" 54
python3 -B merge.py "$tmp" "$tmp/u21.gz" --v21 "$tmp/v21.gz"
python3 -B merge.py "$tmp" "$tmp/u21.gz" --verify
```

A merged copy is distributed in [../atlas/u21.gz](../atlas/u21.gz). In a fresh scratch directory run `python3 -B merge.py "$tmp" ../atlas/u21.gz --verify` to audit this copy. The first step above can be skipped if the sealed earlier atlas is available. The last step alone works with the merged file. The array uses the eight little-endian unsigned words per record of the earlier atlas. The SHA-256 of the uncompressed bytes is `f74e2bba7f77483fd9e781cc48d53baef44ddcd3521e8cb7242aaf22dc0491c4`.

The two new rooted scans generated 239,459 and 1,159,202 lines in 43.352 and 270.256 CPU seconds. Canonicalization, merging and the first mass check took 22.041 CPU seconds. Checking the resulting table again used 10.397 CPU seconds. The highest child RSS observed was 324,712 KiB. These timings exclude earlier computations and pilots.

