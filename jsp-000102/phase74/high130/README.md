# The 104 + 105 split at a 13-hole side

A square-free graph of profile $(88,85^7)$ cannot have a seven-dimensional side with 51 designated edges, 246 other edges, and a minimum ordinary direction of size 37 giving two prisms with 130 edges each, of which 26 and 25 are designated. This is a computational result. The full graph outside the specified side is unrestricted. The proof uses the previously excluded 247 case at the same minimum and the nine remaining quotas of [the far screen](../../phase73/near246/screen.json). It gives no exclusion for other minima on its own.

## Geometry and coverage

Write $i$ for the normal of the seven-dimensional side, $j$ for the cut of size 37 and $h$ for the designated direction. The two near prisms have five ordinary directions and one designated direction. Their ordinary counts sum to 104 and 105. Call them L and H, respectively. The far ordinary sum is $6\cdot85-246=264$, so both far sheets perpendicular to $h$ have 132 edges each by the six-cube bound. The far designated count is 37. Each of the six ordinary quotas in the far side is the complement in 85 of its near quota.

[The independent marked census and audit](../direct/HIGH130.md) checks the input lists and the full initial group partition, including their placement multiplicities. There are 40,756 H and 421 L classes. For a fixed H, summing distinct labelled low placements compatible with the nine quotas gives 80,077,168,128 over all H. The actual enumeration in this directory works on groups instead.

* Normalize by the hole word and **ordered** column counts. Within each key, take small groups with the same designated edges and a common graph of at least 120 edges. Fix the H group and position the L group by all $64\cdot5!$ signed permutations preserving the designated direction. The absence of any stabilizer reduction at this step allows repeated placements.
* An edge individually addable in H must have its L homologue and both incident $j$ joins selected. Otherwise add it in H, and remove its far homologue across $i$ if selected or another far edge in that same ordinary direction. Every new square would have to use the added edge, and all such squares are prevented. The resulting near side has 247 ordinary edges with $j$ still 37 and the same designated holes. The [247 exclusion](../direct/README.md) rules this out. This search never assumes that *all* prisms are saturated.
* At each node of a binary partition, the algorithm stores the common compulsory sites and required edges. The common graph of L and H cannot have two selected joins at the ends of an edge. Neighbors of compulsory sites are forbidden. Their count plus the size of a matching on the remaining sites is at most $64-37=27$. At equality all unmatched residual vertices must be selected. Alternating paths give more exposed vertices and hence more mandatory joins. At a leaf with slack, disjoint alternating trees cover every possible join set by the [bucket argument](../../phase73/odd58/README.md). The checks on the covered leaves and both children are detailed in [the separate audit](../direct/HIGH130.md).
* Early output represents a family by compulsory ordinary edges and joins. The threshold 226 governs when to stop subdividing. It is never a required graph density. The emitted records preserve all designated sites and the **true** six quotas. The packing step permutes each position and its quota together. It may also interchange the two ordinary sheets. It stores a common subgraph and checks containment in every assigned member. The threshold 215 and the per-sheet threshold 97 control merging only.

## Ordered far pairs

The [132-edge atlas](../../phase64/census/atlas132.json.gz) has 122 representatives and 3,375,360 labelled graphs. A pair of compatible far sheets $F_0,F_1$ needs an independent set of 37 designated sites in their common graph. Thus a matching of size 28 excludes the pair. The builder tests one translated representative per first sheet against every compatible second sheet, then translates both sheets together. It fills both ordered cases by transposition for different complementary quotas. For equal quotas it processes each first-sheet translation class. It checks uniqueness and quotas. The sparse bank stores positions in the original cube, without quotienting the position of the far pair relative to the near sheets.

For near sheets $N_0,N_1$, choose matchings $P_0,P_1$ in the intersections with $F_0,F_1$. Their edges require distinct omissions among the 128 available $i$-joins. Only 43 omissions are permitted. Let $W$ consist of sites selected in the near designated column and exposed by both matchings. Each far designated edge selected in $W$ forces another omitted join. Choose a matching $P_2$ in $F_0\cap F_1$ avoiding $W$. At least $|P_2|$ of the 27 omitted far designated sites lie outside $W$. Thus every extension requires

$$|P_0|+|P_1|+|P_2|+|W|\le 70.$$

A subset of the exposed sites is also valid. The first implementation can additionally use forced far designated sites when the far matching is tight. It directly matches the two ordinary intersections together with the common compulsory designated edges on 128 vertices.

## Two exhaustive runs

[The audit](audit.json) gives one row per ascending quota. Its nine columns, in order, count compatible near group placements, feasible roots, emitted near records, packed near records, compatible ordered far pairs before and after the size-27 bound, near–far combinations, combinations left after the first exact matching bound, and coarse exceptions.

The 3,780,897,024 root placements yield 48,939,299 near records and 9,300,855 packed records. The far bank shrinks from 7,193,812,992 to 1,324,928 ordered pairs, summed across the nine sectors. The same-sector product totals 4,496,265,265,280. The primary sweep leaves 280 pairs for explicit inspection. Of these, 270 have direct triple certificates and two more have certificates after optimizing the exposed sites. For the remaining eight, [members.py](members.py) searches the pre-packing stream for **all** aligned records that contain the coarse board, allowing either order of the two sheets. This includes every assigned record. The 55 resulting records each have a triple certificate. [control.ready()](control.py) returns and checks all 327 final physical records. The raw coarse records with a missing certificate must be supplemented with [refine.json.gz](refine.json.gz) and [members.json.gz](members.json.gz).

The second implementation uses odd endpoints with coordinate 5 dropped, different greedy orders and disjoint length-three augmentations restricted to one direction at a time. Its CPU test uses only the three-matching inequality. The only eight exceptions are exactly the same pairs that require the 55-member refinement. The two sweeps share the grouped inputs, sparse bank and CUDA dispatch code. The alternate near sweep rechecks all raw output hashes with a different device prefilter and the same CPU refinement. These are native computations. The Lean packing lemmas do not certify the exhaustive native enumerations.

## Reproduction

From this directory, the quick check reads the 130-edge atlas, verifies the summary counts and the identities of the exceptions, and checks every explicit physical ticket. It does not rerun the enumeration.

```sh
python3 -B control.py
```

Full regeneration requires Linux or WSL, Python 3.11+, g++ with C++20 and BMI2, and about 7 GiB free scratch space. The recorded runs used CUDA 12.4 and an RTX 4090 Laptop GPU. Adjust the CUDA include directory and PTX target as needed. Each stage compares numerical results and stream hashes against its local JSON ledger. Leave off the recording flags.

```sh
w=$(mktemp -d)
inc=/usr/local/cuda/include
python3 -B counts.py
python3 -B far.py "$w" --source
python3 -B again.py "$w"
nvcc -std=c++17 -ptx -arch=compute_86 filter.cu -o "$w/m.ptx"
nvcc -std=c++17 -ptx -arch=compute_86 "$w/f.cu" -o "$w/f.ptx"
nvcc -std=c++17 -ptx -arch=compute_86 other.cu -o "$w/o.ptx"
nvcc -std=c++17 -ptx -arch=compute_86 "$w/again.cu" -o "$w/u.ptx"
python3 -B build.py "$w" --setup --ptx "$w/m.ptx" --include "$inc"
python3 -B build.py "$w" --pack 215
python3 -B far.py "$w" --compile --make --replay --ptx "$w/f.ptx" --include "$inc"
python3 -B tickets.py "$w"
python3 -B refine.py
python3 -B members.py "$w"
python3 -B other.py "$w" --compile --ptx "$w/o.ptx" --include "$inc"
python3 -B again.py "$w" --ptx "$w/u.ptx"
python3 -B control.py --sample "$w" --ptxs "$w/m.ptx" "$w/f.ptx"
python3 -B control.py
```

CPU-only builds are available by omitting PTX from the build and sweep commands. The two full CPU far sweeps have not been timed and are likely impractical. The optional sample control compares CPU and GPU outputs, including a coarse exception. The independent CPU check in [direct](../direct/clusters.py) regenerates the first near sector.

## Measured resources

The primary cluster and 36 scan, packing, partner-bank and far-sweep jobs used 320.566 host CPU seconds and 429.966 cumulative wall seconds. Peak child RSS was 1,449,428 KiB. Finding, refining and expanding the tickets took 2.10, 1.22 and 6.25 CPU seconds, respectively. The second full far sweep took 80.004 CPU seconds and 187.357 wall seconds. The alternate full near filter took 117.675 CPU seconds and 121.925 wall seconds and has its own [receipt](again.json). The CPU/GPU sample took 10.05 CPU seconds including compilation. These figures exclude the upstream catalogues, pilot runs and standalone compilation. The memory figures exclude device memory.

