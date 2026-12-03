# The 103+106 case with a size-37 joining column

Consider a near Q7 in a square-free graph of profile (88,85⁷), reached across an ordinary cut i. Its heavy column has 51 edges, its ordinary columns total 246, and its least ordinary column j has 37 edges. On cutting along j the two Q6 prisms considered here have heavy counts 26 and 25 and ordinary totals 103 and 106. The opposite main Q7 must have 37 heavy edges and 264 ordinary edges. Its two ordinary Q6 sheets consequently each have 132 edges.

**Conditional exclusion.** If the two near cases 104+106 and 103+107 with the same heavy counts and 37-column are impossible in profile A, then 103+106 is also impossible. This calculation uses the Q6 catalogues and the nine possible ordered quota types. It imposes no translation period, odd-square restriction or regularity assumption. It does not cover the other splits of 209.

## Reduction

The quota check has a short independent derivation. Across the marked direction the slots for each ordinary direction can be doubly selected only next to a hole, so each column has at most 32+13 edges. For four ordinary directions, partition into four Q5 prisms with hole counts h summing to 13. Each prism has at most 36+2h ordinary edges. For h≤2 use its 32 slots and at most 4h extra copies. For h≥4 use total size ≤56, leaving at most 40+h ordinary edges. For h=3 an ordinary total of 43 would attain size 56 with a column of 13, excluded by the extremal Q5 catalogue (maximum column 12). Thus any four ordinary counts total at most 170. Combining these bounds with all relative permutations of spectra of size-132 far sheets and a minimum of 37 reproduces the nine quota types from scratch in domain.py.

Call an absent edge addable in a graph if its insertion preserves square-freeness. The five internal ordinary directions of either prism may have addable edges. Every such edge must be blocked within the near Q7. Otherwise insert it in the near side and, if selected, erase its parallel copy across i. If that copy is absent erase any far edge in its direction. Only a single possible square across i could use the added edge, and this exchange avoids it. A far edge exists since the quota is 85 and the near side has only 64 slots per direction. The changed near graph would have the excluded count 247, with j unchanged at 37. Blocking is therefore mandatory. The parallel edge in the other prism must be selected, and **both endpoints must be joining sites along j**.

For each prism with an addable ordinary edge, insert one such edge independently, inside that prism. This temporarily creates a parent graph, without requiring simultaneous surface compatibility. The two parents have sizes 129 or 130 on the low side, 131 or 132 on the high side. Each unpromoted prism has no addable ordinary edges. Each inserted edge is now common to both parents. When two are inserted they are distinct, since its parallel edge was already present in the other child. Enumerate the parent placements by fixing the low side, enumerating all marked isometries of the high side and removing identical images. A prism's marked axis is unique. Normalize it to index 5. We retain all nine quota types for which the opposite 132+132 sheets could have the required column sums, and allow every direction assignment of the promoted edges. Only seven quota types have support here.

In the common child graph a size-37 independent set of the 64 vertices supplies legal joining sites. Its complement covers all common edges. Each parent insertion increases the common maximum matching number by at most one. The threshold for t insertions is thus 27+t. Four directional greedy matchings give safe lower bounds before the exact augmenting path test.

| Promoted prisms | Parent placements | Parents passing rank | Child records |
|---|---:|---:|---:|
| Neither | 5,159,431,552 | 554,894 | 554,894 |
| Low | 163,953,408 | 307,617 | 417,565 |
| High | 717,115,392 | 1,145,197 | 1,567,510 |
| Both | 12,933,120 | 1,338,115 | 1,203,127 |

These are covering records, which may have duplicates. The designated parents are read from near129/atlas.gz, phase73/min37/prisms.json.gz and phase64/census/atlas{131,132}.json.gz. The checked lower atlas stream and phase74/equality/volume.json.gz include the orbit weights. Saturation and the quota prefilter reduce 144,984,326,272 possible lower-rooted placements to 6,053,433,472 parent trials.

## Removing promotions

An edge contained in every maximum matching is essential. At rank 27+t every chosen deletion must be essential, since any maximum matching avoiding it would still leave at least 28 edges after the t deletions. The code eliminates matched edges alternatingly reachable from a free endpoint and those lying on an alternating cycle. Changing along such a path or cycle produces a matching of the same size omitting that edge. Conversely, the symmetric difference with any other maximum matching comprises alternating cycles and even paths. A path with unequal counts would augment one of the maximum matchings. This proves the test.

At lower rank try all common ordinary deletions. With two distinct deletions, screening one at a time against cover cost 28 remains safe. Reinstate the other edge and add one of its endpoints to the size-27 child cover. At least one endpoint avoids the two compulsory endpoints of the first edge.

After deletion, find every addable ordinary edge in both children, enforce opposite presence, and form the set R of all compulsory endpoints. For common graph D, reject if R is not independent. Otherwise the minimum cost of a cover avoiding R is

    |N(R)| + matching_number(D minus R and N(R)).

This follows by forcing all neighbours into the cover, then applying Kőnig's theorem to the bipartite remainder. At cost 27, unmatched vertices in the remainder cannot be covered. Reachability by even-length alternating paths propagates this compulsory independent-set membership. At lower cost only R is retained. The audit checks the compulsory core and essential-edge test against exhaustive independent sets on all 65,536 labelled subgraphs of K4,4, including 524,288 edge deletions.

## Alignment and terminal

The reverse check in direct.py never promotes edges. From the low original prism catalogue take four roots per spectrum/addability stratum (seed 74246), giving 60 roots. Move these low prisms while fixing the original high prism instead. Scan each prism's actual coordinate squares to mark exactly those absent edges which would complete a square. For any eligible pair, reconstruct mandatory sites by forbidding each optional vertex in turn and recomputing the residual matching number. Across 91,622,400 quota-compatible placements this gave 2,164 feasible labelled pairs and 2,152 distinct aligned core records, all found verbatim in the full parent-based ledger. This check shares the catalogue, quota, motion, matching and alignment primitives. It tests a stratified subset independently of the promotion and essential-edge optimizations. It took 9.58 CPU seconds.

Each row of a child stream follows the 19-field format in phase73/min37. Its joining sites are a subset of every admissible exact choice. Sort the ordinary quotas, minimize the pair of heavy hole masks lexicographically, then normalize the ordinary sheets, allowing their exchange. The two six-bit prism positions become the two ordinary sheets with bit 5 denoting the joining direction. There are 4,240 mask/quota bins. The greedy grouping intersects physical edges in each sheet. The loss allowance on each sheet is max(0,12 minus the initial number of unfixed joins). This leaves 387,677 groups in a fixed order and 328,000 taking the best of eight orders with an optional sheet flip. The latter includes 35,936 cores with more than 24 unfixed edges. No candidate was removed for having a small core.

For each source row in order 00,10,01,11 the binary map stores a little-endian uint32 group index and uint16 motion. The motion is 64 times the index of a permutation of the first five axes in lexicographic order, plus 32 for a sheet exchange, plus a five-bit translation after permutation. The j axis is unchanged. verify.cpp reconstructs inverse maps on physical vertices and edges independently and verifies every original sheet contains its assigned core. It also checks the quotas, masks and loss bounds.

For near ordinary sheets N0,N1 and far sheets F0,F1, take matchings of sizes a,b in their respective intersections. Their edges force at least a+b of the 128 crossing sites to be absent. The two far sheets must separately admit 37 heavy sites, so their common matching has size at most 27. Let W be the near selected heavy sites exposed by both ordinary matchings. For any far heavy selection of 37 sites, each selected site in W forces one additional absent crossing site. A far common matching outside W of size c forces c of the 27 omitted far heavy sites to lie outside W. Therefore a+b+|W|+c ≤ 43+27 = 70. Trying alternative matchings is safe, since each such inequality is necessary. Grouped cores only discard edges, so these same arguments apply.

The uncapped scan of 328,000 grouped rows found 18,323,937 far pairs with a+b ≤ 43 and 65,934 also meeting the far common matching threshold. **Zero passed the exposed-site inequality.** The uncapped receipt records the complete output fingerprint. A preliminary capped run left 392 undecided rows and contributes nothing to the proof. The snapshot alternate.cpp is the output of phase73/odd58/alternate.py's source function. It uses the same inherited far comparison, with bit 0 dropped in the even-side encoding. The full run uses the GPU greedy filter followed by CPU maximum matching. A CPU-only sample of 1,024 groups reproduced the GPU results there. This is native exhaustive verification, outside Lean and without an UNSAT proof log.

## Replay

Run these commands in this directory using Linux or WSL, Python 3.11+, g++ with C++20, and about 1.5 GiB of temporary storage. Files are only written under the paths supplied as outputs. JSON fingerprints are checked.

    python3 -B domain.py
    python3 -B parent.py
    python3 -B lift.py
    python3 -B audit.py
    for mode in 00 10 01 11; do python3 -B roots.py "$mode" /tmp/b"$mode" --timeout 600; done
    python3 -B children.py /tmp/b /tmp/c74- --timeout 300
    python3 -B align.py /tmp/c74- /tmp/align74
    python3 -B direct.py /tmp/align74
    python3 -B fit.py 12 /tmp/align74 /tmp/fit74
    python3 -B verify.py /tmp/c74- /tmp/fit74 fit12
    python3 -B far.py /tmp/ac74 /tmp/fit74 --sample 1024 --build

To run the complete terminal on CPU, omit --sample and allow more time.

    python3 -B far.py /tmp/ac74 /tmp/fit74 --build --timeout 7200

For CUDA, compile the supplied kernel to PTX for the installed GPU with nvcc, then pass its pathname and the CUDA header directory.

    nvcc -std=c++17 -ptx ../../phase73/odd58/check.cu -o /tmp/check.ptx
    python3 -B far.py /tmp/unc74 /tmp/fit74 --ptx /tmp/check.ptx --include /path/to/cuda/include --build --timeout 600

To rebuild the other grouping, use the following.

    python3 -B group.py 12 /tmp/align74 /tmp/g74d12
    python3 -B verify.py /tmp/c74- /tmp/g74d12 group12

The four parent surveys took 181.62 CPU seconds, children 23.89, alignment 6.68, eight-order grouping 16.78, independent map verification 4.85 and the uncapped GPU-assisted terminal 21.90 CPU seconds including compilation. Peak child RSS for that terminal was 336,760 KiB. The stated RSS excludes GPU memory. These component totals exclude pilot runs, the optional grouping and upstream catalogue generation.
