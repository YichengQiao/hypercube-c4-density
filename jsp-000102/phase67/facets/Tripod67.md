# A physical seven-cube proof of the tripod bound

`Tripod67.physicalPairBound` proves
`Facet67.pairs (Facet67.histogram G H false) ≤ 480` for every two layers
of six-bit incidence masks. Its three hypotheses have direct edge meanings.
The two ends of every horizontal edge agree, neither horizontal layer has
a filled square, and no vertical square has all four edges. A true entry of
H means the corresponding vertical edge is missing.

On an intact vertical edge, each unordered pair of selected horizontal
directions at one endpoint gives a three-edge star. These are exactly the
terms of the histogram weighted by the binomial coefficient of the horizontal
degree. The 15 direction pairs and 16 base points per pair give 240 vertical
three-cubes. On either parity side of any one of these cubes two full stars
would force a filled square. For roots in the same layer it is a horizontal
square. For roots in different layers it is a vertical square, using horizontal
endpoint agreement. There are consequently at most two full stars in each
three-cube. The proof checks a permutation of the **1,920 individually
labelled possible rooted stars** to transfer this per-cube bound to the
histogram for an arbitrary G and H.

`Tripod67.elevenFromPhysicalTripods` feeds the conclusion to
`Facet67.eleven`. Its remaining premises are the two histogram mass
relations, the 492-degree lower bound and the 3,168-price upper bound.
The general tripod inequality itself uses none of those premises.

Clean replay was performed under Windows with Lean 4.19.0. Copy the three
source files alone into an empty directory. In PowerShell, with the Lean
4.19 executable on PATH, run

```powershell
$env:LEAN_PATH = (Get-Location).Path
lean -j1 -o Shore67.olean Shore67.lean
lean -j1 -o Facet67.olean Facet67.lean
lean -j1 -o Tripod67.olean Tripod67.lean
```

The three clean invocations took 2.099, 5.705 and 1.293 wall seconds.
`#print axioms` for each new theorem reported
`[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`.
Finite mask and incidence checks use `native_decide`. An exploratory direct
replacement with kernel reduction was cut off at five seconds. The checked
source has SHA-256 `e841f9165ccbf8a85175b317c2d31e65b9abd133d83a6c19a29a99113407a1cd`.
