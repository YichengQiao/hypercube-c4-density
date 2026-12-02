# Physical exclusion for mask 2613

Suppose a square-free subgraph of the physical eight-dimensional cube has 85 retained edges in each of directions 0 through 4. In direction 7 it cannot contain all crossings outside the 40 holes at base addresses marked in `0x1802bd44db20810718e20044002e817`. The graph may contain extra crossing edges inside those holes. Directions 5 and 6 have no count requirement. The theorem is `Exceptional63.excludes` in [Exceptional63.lean](Exceptional63.lean).

Split the base seven-cube by the bits in directions 5 and 6. The four cells partition the horizontal edges in directions 0 through 4, counting both layers. Since these directions carry 425 edges, one cell has at least 107. Map a vertex of the standard five-cube into cell $r$ by permuting axes as $[0,4,1,2,3]$, translating by the corresponding five-bit word in $[7,20,18,1]$, and adding $32r$. On each cell the given crossing-hole pattern pulls back to the 32-bit integer 18575904. Retain only the required crossings. Both horizontal layers and all 80 joining squares come from actual coordinate squares of the eight-cube. The local cap for the two horizontal layers is 106. This contradicts the edge count. The cap is attained locally by horizontal layers with 55 and 51 edges. [Physical partition](Transfer63.lean) · [Local formula and sharpness](../localproof/MaskBridge63.lean)

The eight-cube graph has sparse edge address `8*lower_endpoint+axis`. Lean verifies a permutation of all 80 horizontal addresses per cell and verifies the four true corners of each of the 240 local faces in each embedding. The arithmetic, addresses and shape checks use ordinary kernel reduction. The final theorem inherits `Lean.ofReduceBool` from the upstream semantic-clause and LRAT checks. This theorem covers the specified chart. Global coordinate symmetries and counts of distinct embeddings are separate claims.

From this directory with Python 3, GCC, the archived certificate/checker sources and Lean 4.19.0, run on Linux or WSL:

```sh
python3 -B exceptional_lean.py --lean /absolute/path/to/lean
```

The script regenerates the physical CNF, checks the DRAT proof in C, produces the LRAT core, compiles the local cap and finally compiles the physical transport in a fresh directory. WSL can use a Windows Lean executable if Windows Python is available. The receipt locks source and generated payload hashes. The recorded run took 81.058 seconds elapsed, including 14.103 seconds rebuilding the local certificate and its Lean modules. Compiling Full62, Transfer63 and Exceptional63 took 51.328, 1.156 and 13.391 Windows CPU seconds. Linux children consumed 1.160 CPU seconds with peak RSS 76,564 KiB. Windows compiler memory was not measured. [Recorded run](exceptional-kernel.json) · [Runner](exceptional_lean.py)
