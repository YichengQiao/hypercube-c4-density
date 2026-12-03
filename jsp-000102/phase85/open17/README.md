# Residual catalogues at distance seventeen

The two catalogues use [the same inverse geometry](../high17/README.md) at D=57, threshold 17 and least crossing count 5 or 7. The necessary overlap is at least six or five respectively, so the three-anchor indexing suffices. The patterns may have shorter repairs. All longer representatives in these two tables also occur in the [radius exclusions](../radius/) by full square pattern under signed permutations. This leaves the following upper bounds on the number of classes to examine at distance seventeen.

| Minimum | Rows | Length 17 | Longer, already excluded |
|---|---|---|---|
| 5 | 85 | 246,924 | 572 |
| 7 | 89 | 243,285 | 7 |

Run in a new directory on Linux/WSL.

    python3 -B census.py /tmp/open85
    python3 -B check.py /tmp/open85

The second command checks every representative as a set of distinct physical cube edges, verifies its square pattern size and least crossing count, and compares complete isometric lists with the radius table. The digests in 5.json and 7.json specify the uncompressed streams. The [comparison](identified.gz) gives the paired indices, starting from zero. The initial run stopped at a 400-second wall-time limit. We resumed from completed groups in the same work directory with `--resume`. The 96.25 CPU seconds in 7.json cover the resumed portion only, followed by 409.96 CPU seconds for 5. A fresh run needs no resume option. Do not reuse a workspace when inputs have changed.

The 256-row price samples for each catalogue have no full-coverage implication. See [fast17](../fast17/).
