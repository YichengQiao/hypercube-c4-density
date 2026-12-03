# Far placements when the near facet has 51+248 and a column of size 37

For a putative profile A graph the far facet has 37 heavy edges and 262 ordinary edges. Its two ordinary six-cubes have at most 132 edges each. This leaves 131+131, 132+130 or 130+132. We require the near and far column sums to equal 85 coordinate by coordinate. See the [paper](../paper.pdf) for the three matching inequalities. The coverage is a native computation. The corresponding Lean parameter is `Terminal73.top`.

| Near ordinary counts in program order | Classes | Mixed ordered spectra | Pairs meeting both separate matching bounds | Joint survivors |
|---|---:|---:|---:|---:|
|41 42 42 43 43 37|88|79|8,390|0|
|41 41 41 43 45 37|3,575|63|8,900,501|0|
|41 41 43 43 43 37|16,204|105|63,523,273|0|

Both orders of the mixed pair are included for every split. All 247 splits were run by the [compact implementation](check/README.md). The expanded implementation also covered all of groups 0 and 1, and group 2 splits [0,58) and [66,89). On the other 24 splits, [sample.json](sample.json) compares 64 evenly spaced near classes against the expanded implementation. Thus 223 splits were checked twice in full. This distinction matters. Three-pass admission statistics depend on the filter but the exact tests agree. All 476 retries closed by changing the matching. Counts are computational visits and need not be globally distinct graphs.

The balanced far split passes the first bound 969,022,163 times and the second 15,633,836 times. No pair passes jointly. The [second implementation](alternative/README.md) repeats that test in full, including an entire translated CPU replay of the one initially inconclusive row.

## Input and binaries

Run from this directory in Linux or WSL. Use Python 3.11+, a C++20 compiler, BMI2 and the CUDA 12.4 toolkit. Set `INC` to the CUDA include directory. On native Linux adapt the CUDA library location if needed. On Windows use host NVCC to create PTX and WSL to run the programs. Windows NVRTC in ../../phase72/mixed/ptx.py is another way to compile the primary kernel.

~~~sh
T=$(mktemp -d)
python3 -B ../min37/export.py --out "$T/all"
python3 -B prepare.py "$T/all" "$T"
python3 -B mixed.py ../atlas "$T"
python3 -B check/inputs.py "$T" "$T/all"
python3 -B build.py "$T"
nvcc -std=c++17 -ptx "$T/filter.cu" -o "$T/g.ptx"
nvcc -std=c++17 -ptx check/kernel.cu -o "$T/ch.ptx"
g++ -std=c++20 -O3 -march=native -DGPU -I"$INC" "$T/scan.cpp" -L/usr/lib/wsl/lib -lcuda -o "$T/run"
g++ -std=c++20 -O3 -march=native -DGPU -I"$T" -I"$INC" split.cpp -L/usr/lib/wsl/lib -lcuda -o "$T/fast"
python3 -B check/fast.py "$INC" "$T/check"
~~~

## Full balanced and mixed coverage

~~~sh
for k in 0 1 2; do
  (cd "$T" && ./run 131 36 g.ptx <"$k" >"a$k")
  gzip -dc "a$k.gz" | cmp - "$T/a$k" || exit 1
done
for f in check/w[012]-*.json; do
  args=$(basename "$f" .json | sed 's/^w//;s/-/ /g')
  python3 -B check/run.py "$T" $args --ptx "$T/ch.ptx" --binary "$T/check" || exit 1
done
python3 -B check/summary.py --full
python3 -B record.py
~~~

The last two commands only read ledgers. The GPU program first constructs disjoint matching edges and some disjoint augmenting paths. When any bound is strong enough it can discard a sheet, independent of optimality. Exact host matching completes the test on the survivors. The per-spectrum exact counts check against the recorded windows. If any application needs a different admission filter, compare only quantities invariant under that change. The reference version, fast version and 58–65 retry are described in [check](check/README.md).

## Independent mixed placements

~~~sh
for w in "0 0 79 b0" "1 0 63 b1" "2 0 37 b2a" "2 37 58 b2b" "2 66 81 b2c" "2 81 89 b2d"; do
  set -- $w
  (cd "$T" && ./fast "$2" "$3" "s$1" g.ptx 32 <"$1" >"$4")
  gzip -dc "$4.gz" | cmp - "$T/$4" || exit 1
done
python3 -B sample.py "$T" "$T/fast" "$T/g.ptx" "$T/check" "$T/ch.ptx"
~~~

The first host implementation used a full loop over the Cartesian product. The source now sorts the first list and skips its suffix as soon as the cost sum exceeds 43, while recording the same product size. The alternate program uses a different parity convention, placement expansion, GPU lower bound and host matching. Both share the upstream catalogues. An agreement of ledgers does not prove a catalogue complete.

## Cost

The balanced primary used 399 host CPU seconds, the balanced alternate 952 plus its CPU tail. The six expanded mixed windows took 2,683 CPU seconds, the full compact windows 3,842. The extra compact repetition of splits 58–65 took 125 CPU seconds and the 24 split sample took 47 CPU seconds. Mixed splits 89 and 103 timed out on preliminary probes of 140 and 1,350 elapsed seconds and were fully restarted. The 103 timeout used peak process memory of 8,496,268 KiB and yielded no accepted row. The compact 103 restart took 458 CPU seconds with 505,600 KiB peak memory. These measures include waiting for a shared local GPU. Some windows ran simultaneously. No sum of these times describes wall time for the project.
