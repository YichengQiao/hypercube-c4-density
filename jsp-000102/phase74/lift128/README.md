# Promotable lower prisms in 102+107

This covers the case of 246 ordinary and 51 heavy edges in a near Q7 of a profile (88,85⁷) graph of Q8, with an ordinary minimal column j of size 37. Cutting on j gives side prisms with six heavy holes and 102 ordinary edges, and seven heavy holes and 107 ordinary edges. **The lower prism must admit at least one internal ordinary insertion for the present computation to apply.** The saturation case requires an independent survey.

Assume the 247/37 near split 103+107 has been excluded. By the exchange proof of [both](../both/README.md), every locally addable lower-prism ordinary edge has its upper copy selected and both endpoints joined. Promote one such edge inside the lower prism. All 65,729 marked-column-26 parents of size 129 are used, including those with addable edges themselves. The upper prism ranges over the four marked-column-25 orbits of size 132, each in every orientation preserving the designated axis. The upper prism is saturated by the size-132 bound.

The two parent spectra must sum to an admissible child spectrum plus a unit increment on one internal axis. Of 2,019,194,880 lower-fixed trials, 1,986,164,736 meet this condition. The parent common graph has matching size at most 28, because undoing the one promotion must allow 37 joining sites. The numbers at ranks 26, 27 and 28 are 327, 2,135,495 and 1,967,174. There were none below 26. Undo every eligible common ordinary edge, using the essential-edge reduction only at rank 28. Recompute **all** locally addable ordinary edges in the child and force all their endpoints. Matching in the remaining graph supplies the necessary joining sites by the method of [both](../both/README.md).

This gives 2,179,960 raw covering records. The number includes duplicate constructions. Signed relabelling puts the hole masks and quotas into 4,078 bins. Intersecting common edges within compatible groups leaves 168,829 covering rows. Each has the 19-field format of phase73/min37. A separate inverse physical map check verifies containment, aligned quotas and every mask for every source record. The 19,609 rows with more than 24 unfixed sites remain fully represented. The grouped output does not assert that any of its rows extends to Q8.

The uncapped alternative terminal of [both](../both/README.md) examined all 168,829 groups. Of 9,879,219 far pairs within the size-43 crossing budget, 34,140 met the far matching threshold and **none** passed the exposed-site test. This conditionally excludes every promotable graph in this split. The GPU-assisted run took 12.27 CPU seconds including the host build, with 336,812 KiB peak child RSS.

## Replay

Use Python 3.11+ with g++ supporting C++20 on Linux or WSL. Include the inputs in ../both/release.txt. The split of the lower prism list at 729 makes each shard fit the 16-bit indexed record format. The four parent/child calls and grouping with independent map check took 126.95 CPU seconds combined, maximum child RSS 313,468 KiB.

    python3 -B generate.py parents 0 729 /tmp/prom-0
    python3 -B generate.py cores 0 729 /tmp/promc-0 --src /tmp/prom-0
    python3 -B generate.py parents 729 65729 /tmp/prom-1 --timeout 500
    python3 -B generate.py cores 729 65729 /tmp/promc-1 --src /tmp/prom-1 --timeout 300
    python3 -B compress.py /tmp/promc- /tmp/lift74 --fit
    python3 -B terminal.py /tmp/lift74 /tmp/check128

The last command defaults to CPU. For GPU pass --ptx and --include as in ../both/README.md.

## Optional count check

    python3 -B mass.py /tmp/mk128/full

Here the input is produced separately by ../marked128/cores.py. The script checks all physical squares, ordinary saturation, pairwise inequivalence and orbit size on each of the 2,351,705 supplied saturated representatives under the 7,680 marked motions. Separately it deletes each of 103 ordinary edges in all 65,729 size-129 marked prisms. Of 6,770,087 deletions, 6,458,681 have one of the requested ordinary spectra. Their independent quotient gives 4,288,116 promotable orbits. For each orbit the sum of the incident parents' weights equals the child orbit weight times its number of addable ordinary edges. Each of the eight spectra agrees with the independent trit-and-colour enumeration. This verifies the supplied saturated list and complements it by an independent exhaustive construction of its promotable counterpart. Completeness of the saturated list still uses the upstream census. The check took 19.02 CPU seconds.

The group file /tmp/lift74 has SHA-256 e822113fb565a0e4b6894bd277400957b8d397e623ccbbd17896008b4df1c089. Its companion /tmp/lift74-map lists little-endian 32-bit group and 16-bit motion indices for records of /tmp/promc-0 followed by /tmp/promc-1. The group motion convention is documented in ../both/README.md. No GPU is needed for the above enumeration.
