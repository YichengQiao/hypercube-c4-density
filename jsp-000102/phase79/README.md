# Repair distances and a local exclusion in the eight-cube

**yicheng qiao · 4 December 2026** · [PDF](paper.pdf) · [TeX](paper.tex) · [Source versions and retrieval time](sources.json)

The [public bounds](https://arxiv.org/abs/2611.27284v2) remain 682 and 683. No 683-edge witness, full-profile exclusion or global refutation is supplied. This update completes the geometric proof of the preceding three-cut inequality and strengthens it. It also completes the matching exclusion for one specified type of seven-dimensional face.

## Theorems and trust

Let $d_i$ be the minimum number of edge toggles for odd parity on both faces perpendicular to $i$. Let $\tau$ be the minimum for all squares. No oddness condition is imposed on the input.

| Result | Lean entry points | Scope |
|---|---|---|
| $d_i+d_j+d_k\ge\min(2\tau,\tau+16,64)$ for distinct axes | Envelope79.triple, Envelope79.two | Pure Lean on physical edges. Any lower bound for $\tau$ and any three repairs are permitted |
| Sum at most 32 gives a full odd repair within half the sum | Threshold79.half | Pure Lean, no prior bound or square-freeness premise |
| Sharpness of 16 and 64 | Witness78.cuts, Witness78.upper, Witness78.lower, Sharp79.high, Sharp79.full, Sharp79.zero, Sharp79.rest | Physical 665- and 512-edge examples, compiled input evaluation. Neither demonstrates sharpness for size 683 |
| Equality at 30 under $\tau\ge15$ | Tight79.equality, Fine79.localRule, Rigidity79.forced, Light79.profile | Pure Lean on physical edges. The color union has 0, 4 or 5 sites. The conditional estimates apply to every admissible choice of repairs |
| Further bounds at size 683 | Empty79.support, Empty79.overlap, Totals79.generic, Totals79.evenOne, Totals79.light, Totals79.profileA | Explicit external hypotheses Empty79.low and Empty79.excluded |
| In A, 51 heavy and 247 ordinary edges on a face force each ordinary count to be at least 39 | Facet79.middle39, Facet79.saturated | Explicit external catalogue and matching predicates, with compiled checks inherited from earlier phases |
| At 246 ordinary, at most two columns equal 38 under the same heavy count | Triple79.finite, Triple79.excludes, Triple79.deficits | Lean checks 35 projected charts and arithmetic. The full argument and catalogue assumptions are in [facet/TRIPLE.md](facet/TRIPLE.md) |

For a 683-edge square-free graph the aggregate bound is 85 across all profiles. In A or B the single even-sized column forces 86 and, if any triple costs 30, **90**. Every triple avoiding this column costs at least 31. The seven odd-sized columns therefore cost at least 75. The external computations for this paragraph are the following.

* The earlier [distance bound 15](../phase77/prior/39.md), [nine empty squares](prior/37.md) and [obstruction to covering all empty squares with four edges](prior/38.md) are cited. These snapshots preserve the original research notes. Some of their relative links refer to the original local archive. This build contains neither their complete raw certificates nor a closed Lean derivation.
* The [four-site elimination](general/README.md) covers all profiles, with 29 core classes and 144 exceptional assignments checked separately. An [independent check](lights/STARS.md) covers the three odd-column configurations of A.
* The [five-site elimination](lights/NEXT.md) uses the [earlier propagation method](prior/49.md). Source kernels are included in lights. The replay without a defect cutoff checks 5,569 supports, 2,337,549 role assignments after filtering and 20,211,742 decision nodes, retaining none. This run avoids the separate $D\ge53$ input.
* The [matching result](facet/README.md) covers all nine remaining local spectra at 247 ordinary edges. The 20 shards of the largest case are inventoried. CPU checks sample the GPU-assisted computation. The full enumeration was not independently repeated.

## Clean reproduction



The shortest route is to copy only Standalone.lean into an empty directory and run `lean -j1 -DwarningAsError=true Standalone.lean` using Lean 4.19.0, commit 6caaee842e94. It imports only Std and prints the axioms of thirteen main statements. All thirteen list exactly `[propext, Classical.choice, Quot.sound]`. For all results, start here with the checkout of tag `q8-repair-bound-v1`, using a previously nonexistent output directory.

~~~sh
python3 -B verify79.py
python3 -B main79.py --lean lean --receipt /tmp/one79.json
python3 -B ../phase76/build76.py /tmp/full79 --lean lean --receipt /tmp/log79.json
python3 -B ../phase76/last76.py /tmp/full79 --lean lean --receipt /tmp/log79.json
python3 -B ../phase77/last77.py /tmp/full79 --lean lean --receipt /tmp/log79.json
python3 -B ../phase78/last78.py /tmp/full79 --lean lean --receipt /tmp/log79.json
python3 -B last79.py /tmp/full79 --lean lean --receipt /tmp/log79.json
~~~



[Single-file log](lean-main.json) · [Modular log with axiom lists](lean-all.json) · [SHA-256 inventory](release-files.json). In the Windows runs the final single-file build used 106.141 CPU seconds and 101.597 elapsed seconds. The 265 modules took 957.170 CPU seconds, 1,048.108 summed elapsed seconds and at most 4,768,064 KiB per process. Development retries are excluded. The proofs of Q8Directions.counterexample_profile, Q8Certificate.atLeast682 and Q8Certificate.plus08_hasCycle are included. No new upper bound for the unrestricted extremal problem is assumed in the main inequality.

On Linux with Python 3.12, g++ and pdfLaTeX use a virtual environment.

~~~sh
python3 -m pip install -r requirements.txt
python3 -B check79.py /tmp/check79.json
python3 -B build_paper.py --output /tmp/paper79.pdf
~~~

The [13 controls](checks.json) used 88.737 CPU seconds. They include independent examples, native four- and five-site checks, the earlier ledger, chart projection and inventory checks. Full GPU-assisted matching regeneration has [separate commands](facet/README.md). Including the recorded auxiliary runs it took 794.97 CPU seconds and peaked at 606,192 KiB of host RAM. Main wall time including GPU was 764.66 seconds. These are component costs, excluding construction of earlier catalogues.

## Open searches

* [Whole profile A](../phase77/decision77.py) remains UNKNOWN. [New model](branches79.py) tests a 51-heavy face with 246 ordinary edges and minimum count 38. The two opposite ordinary sheets must then attain the six-cube bound 132. The [prior screen](../phase73/near246/screen.py) supplies 24 spectra. Put the heavy axis at 0 and reflect axis 1 to place the selected face at zero. Sort ordinary counts by permuting axes 2 through 7, then use independent reflections of those six axes to normalize their weighted faces. All counts and saturation tests are preserved. A missing ordinary edge outside a designated column of 38 must have one of six potential internal squares with the other three edges present. If two columns have 38 this applies to all ordinary edges. Each auxiliary indicator implies those three literals. Choosing any completing square extends each valid physical assignment.
* [Run log](branches.json). Shared base of 31,159 variables and 190,213 clauses before case units. All 24 CaDiCaL195 runs returned UNKNOWN at 18,000 conflicts each, using 36.358 CPU seconds and peak 116,384 KiB. Run `python3 -B branches79.py --record` in a disposable checkout to repeat the solve. Without the flag it checks the model and unit hashes. The separate triple-column argument eliminates one spectrum. **Sixteen with a single 38 and seven with two remain.** Faces with a different heavy count, larger minimum or different ordinary total are outside this test.
* [Historical ledger](../phase59/). Replayed through phase66/native.py. The 3,521-type target has $D=53$, minimum 9, shores 16 and 28, $(l,s)=(9,2)$ and distance two between the vertical positions. Earlier closure applies under A and the designated normalization. No new full Lean refutation of this domain is asserted. B and C have no new decision certificate. The upper bound 683 remains external to Lean.
