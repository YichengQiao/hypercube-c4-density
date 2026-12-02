# Simultaneously extending high seven-faces

*Historical method note used by the 3 December 2026 preprint. Commands below describe the original study. See the [public replay instructions](../../../README.md) for the release workflow. Paths marked “archive” identify supporting material in the cumulative study.*

The unrestricted limiting edge density satisfies **π ≤ 0.590882363799178403**, rounded upward. The exact rational in [terminal.json](terminal.json) decreases the stage-50 bound by about 2.213 × 10⁻¹⁵. We use the external seven-dimensional coverage theorem and flag data of Zhou et al. and the [previous averaging proof](../../phase50/high/README.md). The new step optimizes all extension choices on a single physical eight-face at once.

Fix one of ten high-scoring seven-facets as the bottom. There are 128 unknown vertical and 448 unknown top edges. A transverse six-face extends one of the 84 bottom five-faces. It is eligible when isometric to a facet of a high type. There are 14 lateral seven-faces. For every bottom restriction we enumerate every eligible extension of a five-face and every extension of a six-face to a high seven-face. The data specify all vertical and opposite horizontal edges. Permutations and translations of the five or six surviving directions and both possible source sides cover every isometry. An exact comparison follows any signature filter. The table uses 488 labelled five-face keys and 116 six-face keys. Catalogues (archive `phase53/price/physical.py`) · [Independent physical verification](../price-audit/README.md)

Let Tₛ be the maximum number of eligible transverse faces in a square-free Q₈ with this bottom and at least s high lateral faces. In root order 0 through 9, T₀ = T₁ = T₂ has respective values **24, 40, 29, 36, 39, 36, 35, 35, 29, 33**. For s=3 only roots 1,3,4,5,9 occur; their values are 35,36,35,36,33. No root permits four high lateral faces. These are attained maxima over all physical eighth-coordinate completions. [All witnesses](joint.json)

Each clean completion selects mutually consistent assignments from the catalogue. Enumerate high lateral assignments on distinct faces and then compatible transverse assignments. A proper coloring of the compatibility graph bounds the number of remaining assignments in a clique. Each branch tests the positive edges for top squares and crossing squares over a present bottom edge. Conversely, set unspecified edges to zero. Agreement preserves every forced zero, and a full square would have been present as soon as all its positive sides were fixed. Direct recounts on each returned graph give the stated maxima. Enumeration (archive `phase53/price/joint.py`)

Put Dₛ = 84 − Tₛ. Use A, S, N₀ and b from the stage-50 proof. If the eight-face has no near facet, the surplus in inequality (1) there is at least 2Dₛ(S−A). With s actual high lateral facets the number of high facets is at most min(4,s+2), including the bottom and its possible high opposite. Divide the surplus by that cap. If a near facet is present it is opposite the unique high facet. An eligible transverse six-face cannot meet a cheap six-face on a five-face, so its upper five-face belongs to two expensive facets of the near top. Its eight expensive facets on seven axes give at most C(8,2)−1 = 27 nonopposite pairs. Thus at least max(57,D₀) transverse faces are ineligible. The single high occurrence earns 2max(57,D₀)(S−A) + 2(N₀−14A) + 7b/8. For each root take the minimum of these shares and divide by 14 by incidence averaging. For each occurrence its charge is at most the actual surplus divided by the actual number of high facets. Hence all charges together are valid on the same physical eight-face.

The new charges enter the preceding 268 high-type rows. Another arithmetic program recomputes the rational bound from 878 four-face scores and 163,840 masks. This mathematical derivation retains the external seven-dimensional theorem, and its full dependency chain remains to be formalized. Terminal arithmetic (archive `phase53/price/terminal.py`) · [Independent checker](audit_terminal.py) · [Zhou et al., v2](https://arxiv.org/abs/2611.27284v2)

From jsp-000102 under Linux or WSL with NumPy and g++ run:

~~~sh
python3 -B phase53/price/domains.py
python3 -B phase53/price/physical.py
python3 -B phase53/price/joint.py
python3 -B phase53/price/terminal.py
python3 -B phase53/price/audit_terminal.py
~~~
