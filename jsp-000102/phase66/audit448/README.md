# Independent review of the A-profile 4,4,8 exclusion

The [direct Lean supplement](../direct448/README.md) also verifies ordinary integer star scores at every site of all five terminal charts using Lean.ofReduceBool. The kernel-only and independent native checks below retain their own receipts.

The 4,4,8 argument covers an arbitrary square-free 683-edge A graph
with three full vertices on the same parity side at those mutual
distances. We reproduced the whole signed enumeration, orbit equivalence,
and all five strict price contradictions. No regular-tournament assumption,
bound on the number of edges in a seven-face, or restricted facet library
was used.

| Exceptional axis in the normalized labelled cube | Signed configurations | Surviving transportation matrices exist |
|---|---:|---:|
| 0, the heavy axis | 139,776 | 0 |
| Each of 1, 2, 3 in its block | 4,096 | 0 |
| Each of 4, 5, 6, 7 in the other block | 4,096 | 21 |
| All eight choices | **168,448** | **84** |
| Representatives 0, 1, 4 | **147,968** | **21** |

Each surviving row in this table is a distinct set of losses and signed
demands for which the integer transportation test succeeds. The table does
not count the number of transportation matrices for a single row.
The two different denominators arise from normalizing the exceptional
axis within the blocks. Taking all 8 axes and then taking orbits gave five
classes with raw sizes 12, 12, 12, 36 and 12. Keeping axes 0,1,4 gives
the usual sizes 3,3,3,9,3.

## From an arbitrary physical graph to the enumeration

Translate the unique root at distance four from both other roots to zero.
The opposite roots are complementary four-sets. Interchange their names
to put the heavy axis into the first one, and identify them with 15 and
240 by an axis permutation sending the heavy axis to 0. Translation
sends the root shore to even parity. All transformations preserve physical
squares and directional edge counts, up to the stated permutation.
Stabilizing these choices still allows arbitrary permutations of axes
1,2,3 and arbitrary permutations of axes 4,5,6,7.

The needed inherited physical premise gives the root-shore degree
histogram 91 of degree five, 34 of degree six, and three of degree
eight for 4,4,8. The alternate histogram with a degree-four vertex
forces 4,4,4. The six-face star budget is the previously cited Zhou
inequality 4S+2c≤632; we did not replay its original exhaustive proof.
For each signed six-face with k roots, the established nonnegative
integer loss is 6r = 316+2c−2S−3k−3(k mod 2). In the 4,4,8 placement
the total loss is six. A direct check counts sixty signed six-faces with
an odd number of roots. Each degree-six vertex with a specified missing
axis pair gives one additional full star on that signed six-face.
Substituting c=k+X into 4S+2c≤632 gives exactly X≤(k mod 2)+2r.

Here is a separate derivation of the signed seven-face constraint. On
this half let a count global degree-six sites, k the roots, m the
degree-six sites missing its fixed axis, and q the degree-five sites
missing that axis. Summing local degrees over its 64 even vertices
counts each internal edge once, so

    f = 256+a+3k+m+q.

When summing the loss over the fourteen signed six-faces in this half,
a vertex of local degree d contributes 2 C(d,6)−8 C(d,3) to the
2c−2S part. For d=4,5,6,7 these contributions are −32,−80,−158,−266.
Summing yields −2048−48a−234k−48q−78m. The remaining terms are
14·316−21k−3u, where u counts odd root cells among those fourteen faces.
Eliminating a+q gives

    16f+10m+2L = 4888−37k−u.

Here (k,u) is (2,8) on side 0 and (1,7) on side 1, on all eight
axes. Thus 8f+5m+L equals 2403 or 2422. The two seven-face edge counts
sum to 683−e_i. Consequently 5(m_0+m_1)+L_0+L_1 = 8e_i−639.
For light axes the total loss is 1 mod 5, and for the heavy axis it is
0 mod 5. The sum of these eight loss totals is twelve. Precisely one
axis has five extra units. Without signs the six physical losses form
a loopless multigraph on axes. If the exceptional axis is heavy, it
uses five different unit light axes and the other two must be paired.
If an exceptional light axis has six losses, each of the other six
light axes is paired to it once and none is paired to the heavy axis.
Every loss now has four choices of its signed six-face. The independent
enumerator tests all 4^6 choices per unsigned pattern, and all admissible
nonnegative integers m_0,m_1; seven-face integrality and f≥0 are its only
conditions on f. The equality of the total signed endpoint demand to 68
also follows from the 34 distinct degree-six sites.

Each site's two missing axes send one ticket in each orientation
between its two signed coordinates. For the signed face F, each ordered
direction has capacity X≤(k mod 2)+2r. Thus a matrix with these entry
capacities and prescribed row and column sums must exist. The C++ audit
constructs a feasible greedy partial integer matrix, then uses alternating
augmenting paths in its row/column residual graph. Each augmentation
increases total flow by one. With a positive deficit, failure to reach a
deficient column gives the usual exhausted cut. The original verifier
uses a separate network implementation and reduces several initial cases
by symmetry. This audit runs the complete raw-labelled set.

## Checking the final prices

The Python verifier canonically compares the actual signed axes, bits and
demand vectors under all 144 permutations of the 3- and 4-axis blocks.
It compares all 21 normalized signatures to the stored list. It then
uses only the five integral tariff files as inputs for the star
calculation. For an even vertex away from the roots, enumerate the
omitted two or three axes. If it lies at distance two from a full root,
the omitted axes must meet the two differing axes; otherwise that root
and vertex complete a coordinate square. Roots have the empty omitted
set. This generates 7,683 allowed (site,omission set) pairs.

For each active face, the internal degree is its dimension less the
number of omitted axes in the face. On a 2- or 3-face two even vertices
cannot both carry their entire internal star: their distance is two and
both would complete the square on these differing axes. For the full-star
and small-face upper bounds, every tariff used has a nonpositive
coefficient. Hence the evaluated weighted score of any physical graph
would be **at least** the weighted right-hand side. The maximum of that
score subject to only one allowed omission set per site is an upper
bound for all graphs. Recomputing the five rows gave

| Group | Required score | Local upper bound | Contradiction margin |
|---|---:|---:|---:|
| 01 | 1,424,281 | 1,415,136 | 9,145 |
| 10 | −1,462,905 | −1,468,330 | 5,425 |
| 13 | 1,282,173 | 1,281,202 | 971 |
| 22 | 411,719 | 406,706 | 5,013 |
| 31 | 2,273,772 | 2,262,678 | 11,094 |

Run `python3 -B check.py` from this directory on Linux/WSL with a C++17
compiler. `audit.json` records the complete check in 1.368 CPU seconds,
2.524 wall seconds, and 109,448 KiB peak, including compilation. Original
inputs read by the audit are `../global/price-{01,10,13,22,31}.json`
and `../global/proof.json` for the row-for-row comparison only. The
original signature enumeration, max-flow routines, and tariff checker are
not imported.

## Lean terminal certificates

`StarPrice66.FiveTotals.exact` recomputes the five compulsory scores from
their grouped integer factors and sums five tables of 128 labelled-site
maxima. `StarPrice66.FiveTotals.positive` reproduces the positive margins
[9145,5425,971,5013,11094]. The kernel reports no axioms for either.
`totals_data.py` checks formation of the RHS factors against each raw
tariff and compares the 128 entries to the physical tables. Certification
of those maxima for the first four groups is the independent native audit
above. `StarPrice66.weak_duality` proves for arbitrary pointwise upper
bounds on a finite list that an assignment reaching a larger required
score is impossible. The kernel reports propext and Quot.sound for this
generic lemma.

**Full raw physical check on group 31.** The 1,005 original signed
multipliers are grouped only by row type and axis mask in `Tariff31.lean`;
each signed placement and integer weight remains explicit. The following
three verified declarations report only propext.

* `StarPrice66.T31.numerical` evaluates the required score from the raw
  signed-axis demands, actual root placement, and signed six-face losses.
  It checks the signs for all upper-bound rows, sum of all 128 local
  maxima, and the integer magnitude bound used by the packed calculation.
  The required and maximal available scores are 2,273,772 and 2,262,678.
* `StarPrice66.T31.packed_sites` kernel-checks the finite Boolean
  certificate on all 128 physical even vertices and all admissible star
  masks. Every site satisfies its stated upper bound and has an admissible
  maximizer.
* `StarPrice66.T31.direct_site` independently computes −4 as the exact
  maximum at physical even vertex 3. This calculation uses the raw rows
  directly and ordinary integer addition on each star.

For the packed certificate, use base 2^48 and give an even vertex v the
digit with index v mod 128. These indices are distinct, since the high
bit is determined by parity. For a raw signed face the product of its
weight and its packed incidence mask adds that price to each of its
physical vertex digits. With a fixed omitted-axis mask w, multiply by
the row's internal star value and sum over the grouped rows. Call this
integer S. Allowed star masks omit zero axes at the three roots and
two or three elsewhere. If a site is a two-bit translate of a root it
must omit one of those two axes. The Lean calculation constructs these
masks directly. Let B denote the packed per-site bound and J the sum of
one digit-unit per site. Then 2^46 J+B−S has at each site the digit
2^46+bound−score. The independently computed absolute-price bound is
strictly below 2^46, also after subtracting 1, so there is neither carry
nor borrowing across digits of these biased values. The 46th guard bit
tests nonnegativity of the margin. Repeating after subtracting J detects
strict inequality. The verifier checks no admissible star exceeds any
site bound and the union of maximizing sites covers every vertex.
This positional interpretation and the link from an arbitrary graph to
the signed configuration are mathematical arguments. The compiled Lean
theorem asserts the computed certificate, the explicit direct site
maximum, and numerical values; it does not on its own formalize the full
4,4,8 theorem.

Run `python3 -B render.py` and `python3 -B totals_data.py` to compare
the raw input transcriptions with their generated sources. Then run
`python3 -B lean_replay.py --lean /path/to/lean` on Lean 4.19.0.
`--totals-only` omits the costly all-site calculation. A clean single-job
compile of `Tariff31.lean` took 28.438 CPU seconds, 28.805 wall seconds
and 3,544,412 KiB peak on Windows. Its core module took 0.875 CPU
seconds, with the actual axiom outputs in `lean-prices.json`. The
additional raw sources for charts 01, 10, 13 and 22 were generated for
optional checking. Only chart 31 has a completed all-site Lean kernel
receipt. A follow-up group-01 build was stopped after 20.984 CPU seconds
and supplied no all-site kernel result; the two completed builds plus
this interrupted one used 50.297 CPU seconds. The five compact sums were
checked separately.
