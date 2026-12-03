# All joining choices for 104 + 106 ordinary edges

The full computation covers the 247-ordinary-edge, 51-marked-edge near Q7 split on a 37-edge ordinary direction into (26+104,25+106). It relies on the complete Q6 censuses and their designated-axis extractions. It produces **2,303,883** near graph orbits. For profile A extensions, the exclusion of 248 ordinary edges at minimum 37 in phase73 permits an additional exchange test. This leaves **178,114** graphs in **141,216** prism pairs. These are necessary candidates. The opposite Q7 and the 85 cross edges still need testing.

## Reproduce

The list in release.txt is relative to jsp-000102. Linux or WSL, g++ supporting C++20 and Python 3.11 or later suffice. Run from this directory with about 2 GiB of free temporary storage.

    python3 -B pairs.py --out /tmp/eq247
    python3 -B joins.py /tmp/eq247 --prefix /tmp/e247
    python3 -B tri.py /tmp/e247-core /tmp/tri74.txt
    python3 -B add.py /tmp/eq247 /tmp/left74

The programs compare deterministic counts and stream digests against the adjacent JSON receipts. The four steps took 72.45, 16.88, 1.35 and 14.49 CPU seconds, respectively. Maximum recorded child RSS was 309,108 KiB. The small file volume.json.gz stores the prism orbit sizes. The stabilizer computation checks each size. This replay does not regenerate the source censuses.

## Coverage

Move the marked axis of each prism to position 5. Fix the upper prism, move the lower through all 120 permutations of the remaining axes and all 64 translations, and remove identical images. Two pairs can agree up to signed permutations fixing the upper prism only by an element of that prism's stabilizer. Keep the lexicographically first lower word under this stabilizer. The two sides are distinguished by their marked counts. Among successful parents there is no nonidentity common stabilizer. The new joining direction is identifiable by its uniquely minimal ordinary count. The full procedure uses none of the sampled or projected mask restrictions in the pilot below.

The joining sites must form an independent set in the common graph of both prisms. By bipartiteness, 37 sites exist exactly when the maximum matching has size at most 27. Among 1,484,405,760 placements, 2,072,020 meet this threshold and 2,070,136 remain after quotienting. The matching has size 26 for 214 pairs and size 27 otherwise. A cover of size 27 selects one endpoint on each matched edge. At matching size 26 it also selects one unmatched vertex or the second endpoint on one matched edge. Exhaust the exceptional choice and propagate the cover implications along all common edges. This gives every joining set. The separate maximal stream includes 222 maximal sets of size 38 and 2,295,453 of size 37.

The binary pair stream uses four little-endian unsigned 16-bit fields for the lower index, upper index, lower motion index and matching size. Motion index is 64 times the lexicographic ordinary permutation index plus the translation. The output format of each text stream agrees with phase73/min37. Its 19 fields encode the marked hole mask, six ordinary direction words in each marked sheet and the six desired counts. For each pair the core retains only sites common to all allowed exact joins. Core and maximal streams keep the *desired* counts even where their selected edge counts differ. Use the exact stream for complete graphs. The three-even-quota substream tri74.txt contains 17,543 cores.

## Exchange test

If an ordinary axis other than the 37-column has an addable edge in the near Q7, add it and remove its far parallel copy if present. Otherwise remove any far selected edge in that direction, which exists by the A quota. The only possible new square crossing the main cut has been prevented. The changed graph preserves profile A and would realize the excluded 248/37 case. Thus every locally addable ordinary prism edge must have its opposite edge selected and both endpoints joined. Lower prisms have none. Of the upper prisms 54 have none and 428 have one. Requiring the opposite edge leaves 1,352,729 pairs. Requiring the endpoints within the union of all size-37 joining sets leaves 141,216 pairs. Testing the two endpoints simultaneously in each exact joining set preserves this number of pairs.

| Five other ordinary quotas | Pairs | Exact graphs | Pairs after exchange | Graphs after exchange |
|---|---:|---:|---:|---:|
|40 41 41 43 45|228665|238412|12093|13187|
|40 41 41 44 44|810|1231|810|1231|
|40 41 42 43 44|3172|4470|3172|4470|
|40 41 43 43 43|651150|725442|35847|44874|
|40 42 42 43 43|3012|3353|1196|1505|
|41 41 41 42 45|76443|80132|4655|5057|
|41 41 41 43 44|83017|89436|6239|7211|
|41 41 42 42 44|2465|3588|2465|3588|
|41 41 42 43 43|1013318|1147038|70331|90082|
|41 42 42 42 43|8084|10781|4408|6909|

## Earlier pilot

The pilot commands below require additional exploratory files outside the minimal release list. Their estimates precede the complete counts above.

This local computation addresses a Q7 with 51 marked and 247 ordinary edges. Fix a 37-edge ordinary axis whose two sides have six and seven marked holes, respectively. Consider only the split of the remaining 210 ordinary edges as 104 and 106. These prisms have totals 130 and 131. A potential Q8 extension of type (88,85⁷) across an ordinary cut requires 263 far ordinary edges split 132+131. No far-sheet orientation, matching or extension is solved here.

An optional near-prism trial, `python3 -B sample.py`, compiles its embedded C++20 source. It checks all pairs at eight random charts per supported quota, seed 7349. In 104 charts with 6,045,192 labelled pairs, 13,070 met the matching threshold of 27. All those pairs had matching number exactly 27 and came from only six charts. They admit 37 independent joining sites by Kőnig's theorem. The run took 2.354 CPU seconds, including compilation and 0.189 seconds for the matching loop, with 293,736 KiB peak child RSS. Linear scaling of the loop alone gives about 32 seconds for all raw pairs. The full working set, setup, listing joining choices and further tests could cost considerably more. Weighting the sample means by their quota stratum sizes estimates about two million passing labelled pairs. This projection is uncertain given the clustering of successes. The per-chart exact counts and measurements are in sample.json.

For each prism the marked axis is unique. A complete unmarked orbit of size V contributes V/6 images with the marked axis at a prescribed index. Project it to its five-bit hole mask and the other five ordered counts. All projected images have the same fiber size by transitivity of the marked isometry group. The pilot sums these fiber sizes and multiplies opposite frequencies exactly where the counts meet a prescribed quota.

| Quantity | Lower prism | Upper prism |
|---|---:|---:|
| Marked edges | 26 | 25 |
| Prism orbits | 421 | 482 |
| Marked-axis labelled graphs | 3,079,680 | 3,686,400 |
| Projected mask/quota orbits | 11 | 6 |
| Labelled mask/quota pairs | 16,800 | 8,160 |

All 120 ordinary permutations in each of the nine spectrum combinations admit far-compatible quotas. Fixing the lower prism gives 1,551,974,400 placements. Fixing the upper gives 1,484,405,760. Choosing the better order by the two spectra gives 1,479,751,680.

Among 16,930 previously enumerated 13-hole/quota charts, 9,828 have physical support in this split. They give 1,017,782,656 ordered pairs at fixed chart representatives. The chart-stabilizer quotient reduces these to **463,617,792 candidate pairs**, before considering the 37 joining sites. All but 1,728 labelled pairs have trivial stabilizer; the rest have stabilizer of order two. The count uses Burnside's lemma as explained in quotient.py.

Run in Linux or WSL with Python 3.11+ and the standard library.

    python3 -B pilot.py
    python3 -B quotient.py

To re-extract the orbit weights from the generated size-130 catalogue, use the following first command.

    python3 -B pilot.py --source ../../../.publication-work/u20.gz

The initial source-based pilot and orbit calculation took 0.748 CPU seconds combined, with 76,396 KiB peak RSS. The proof boundary includes the upstream class and orbit-size censuses in phase64/census and phase73/sixwide, the marked extraction in phase73/min37, and the necessary charts in phase73/near247/37.json.gz. jobs.json.gz lists zero-based source row and raw pair count. orbits.json.gz appends stabilizer order, nonidentity fixed-pair count and orbit count. All implied work estimates are counts of graph pairs, without any estimate for the number of subsequent gluing choices.
