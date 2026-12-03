# Independent placement test for two far sheets of size 131

Consider profile $(88,85^7)$ with 51 selected heavy edges in a fixed light face. This audit takes the 19,867 labelled representatives with 248 ordinary edges and smallest ordinary column 37 from [min37](../../min37/README.md). It allows the opposite light face to contain any ordered pair of square-free six-cubes with 131 edges each. The other split, 130+132, needs its own test.

## Exhaustion

The two placed six-cubes must add to the coordinatewise complement of the near counts in 85. We read all 12,114 representatives in the phase64 size-131 census. For each of the 720 permutations, retain it if the remaining ordered quota, after sorting, is a spectrum in the census. Try every translation. If an orbit has size $L$ and $m$ permutations pass, exactly $Lm/720$ distinct placements must result by orbit-stabilizer. Check this for every orbit. The six-cube positions use the even and odd endpoints independently, dropping bit zero. This alternate labelling, the staged scans, augmenting paths and selected unmatched vertices come from the alternate implementation in phase72/bulk. The source templates and GPU host are shared with that stage. The input selection, low-dimensional catalogues and initial ordering are shared with the primary route.

Each sheet has 64 possible connecting sites across the cut. A common ordinary edge of its near and far layers forbids simultaneous selection of both incident sites. If the two maximum matchings have sizes $a,b$, at least $a+b$ sites are absent, so $a+b\le43$ is necessary. Scan both placement lists using initial bounds 20 and 22 in the order determined by their sizes. If neither threshold holds the sum is at least 44. For each list rescan up to 43 minus the minimum feasible size in the opposite initial list. This recovers every pair with sum at most 43. The GPU discards placements only on a greedy matching lower bound. The CPU computes exact maximum matchings for remaining cases.

The far heavy column must contain 37 edges, hence the two far layers can have common matching number at most 27. Let $W$ be the sites where the near heavy edge is present and both cross-cut sites are unmatched by the two ordinary matchings. At each site in $W$ at least one of the two cross-cut edges and the far heavy edge must be absent. A matching of size $r$ in the common far graph outside $W$ charges further far absences. All these charges use disjoint variables, giving the necessary test

$$a+b+|W|+r\le 43+27=70.$$

For rows with surviving pairs, `tails.py` translates the entire near face by XOR in the six ordinary bits, then exhausts **all** compatible opposite placements again on the CPU. The far banks are closed under that translation, and the quotas remain fixed. Different maximum matchings can expose different unmatched vertices. One translated scan with no survivors is enough for an entire row.

## Reproduction

Use Linux or WSL, Python 3.11+, g++ with C++20 and BMI2. Run from this directory.

```sh
python3 -B check.py
python3 -B tails.py
```

The first command checks source and atlas seals, every archived count row, and the assignment of all exceptions to translated scans. The second re-executes the translated scans from the archived physical rows. To reconstruct the whole input and independently bind those physical rows to their origins, run

```sh
d=$(mktemp -d)
w=$(mktemp -d)
python3 -B ../../min37/export.py --out "$d/all"
python3 -B ../prepare.py "$d/all" "$d"
python3 -B build.py "$w"
nvcc -std=c++17 -ptx -arch=compute_86 "$w/lower.cu" -o "$w/lower.ptx"
python3 -B run.py "$d" "$w" --ptx "$w/lower.ptx" --include /usr/local/cuda/include
python3 -B tails.py --data "$d"
```

The input regeneration requires the dependencies of min37, including python-sat. Adjust the NVIDIA architecture and include directory as needed. The CPU-only alternative omits the CUDA compilation and `--ptx` and needs a much larger `--time` limit. A full CPU-only run has not been timed. With primary outputs `a0`, `a1`, `a2` in the data directory the runner also compares the two separate matching counts row by row. It always checks the uncompressed alternate ledgers and exact input hashes. All results in this directory use native exhaustive computation. No Lean enumeration theorem is claimed here.

## Recorded run

| Batch | Near rows | Labelled placements in bank | Pass ordinary matching | Pass both matchings | Pass first joint test |
|---:|---:|---:|---:|---:|---:|
|0|88|52,074,112|545,333|6,592|0|
|1|3,575|18,320,640|177,214,547|2,771,745|0|
|2|16,204|46,447,488|791,262,283|12,855,499|1|

The two counts of pairs passing the separate matching bounds agreed with the primary scan on **every row**. The sole initial exception was batch 2 row 2944. Translation by 63 gave unchanged separate counts of 43,032 and 2,507, with **zero** pairs passing the joint test. The three input streams and the atlas were regenerated and compared byte for byte before rerunning the tail from the fresh input. The CPU tail also passed from the standalone archived row.

The elapsed limit of 780 seconds interrupted batch 2 after 15,408 whole rows with overlapping GPU work. The interruption used 780.51 CPU seconds per Linux process accounting. We retained the complete flushed prefix, whose uncompressed SHA-256 is `7024d37cd003dd6e9f2bfdddff33d7a89b83e0137d1b74199e80d6f23f06e709`. We ran the unchanged binary source on the same quota header and final 796 rows, then added 15,408 to each index in that output. The 16,204 checked rows are consecutive. The default replay directly runs the complete third batch with a longer limit and compares with the rejoined output.

Recorded CPU costs including the respective bank constructions were 8.110, 98.851 and 844.654 seconds (780.51 + 64.144). These exclude compilation, input regeneration and the CPU tail. The highest recorded child RSS was 2,879,404 KiB. The tail cost 11.678 CPU seconds initially and 11.861 on replay. The three JSON receipts give the exact source, input and ledger hashes. Batch 2 reports the interrupted cost separately, and its scan timings cover the final 796 rows.
