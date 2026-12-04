# Three, two or one vertical edit at minimum incidence nine

Let $G$ be square-free of size 683 with $D=57$ even squares. We use the prior minimum repair size 15. A repair toggles edges to make every square odd. Choose a minimizing direction $i$ of incidence nine, and minimize the number $z$ of vertical edits among all closest repairs. This calculation excludes $z>0$. Together with [the flat calculation](../nine/) it excludes minimum incidence nine for **all** direction-count profiles.

Use the proof of [the multiple-site enumeration](../../phase84/v9/README.md) and [the one-site extension](../../phase84/one9/README.md) with horizontal defect sum **48**. Strict copying still gives facet minima at least four. By the same previously enumerated facet bounds each facet therefore has at least 16 even squares. Both weights are even and neither exceeds 32. We interchange facets if necessary. For equal list sizes the seeded facet can have the smaller weight. For four sites, horizontal cancellations would have to number nine. At most seven are possible by the same arm classification and internal direction argument, formalized arithmetically by `Nine89.square`. The z, list lengths and radial slots have exactly the same bounds as at 55 defects. The native geometry uses the [57-defect code](../../phase88/arms/), including checks for improving cuts or an alternative closest word containing a zero-loss edit. No flat rejection is needed on this side of the proof.

The five groups in [check.json](check.json) have **17,143,466 charts** and 27,485,475 roles passed to the physical test. Ten roles on eight charts needed the longer test. The scalar replay rejected all ten. All native generation, scoring and the stated quotient audits together used 2,983.13 CPU seconds. The independent verifier rebuilds the complete physical square key of every emitted literal before the second quotient. In addition, the five audits check respectively 13,432 (multiple sites), 37,847, 151,000, 167,414 and 21,564 outputs of separately generated samples. Nonmatches require a concrete cut of lower weight or a tied cut with a zero-loss edge. The samples are stratified by size and weight, or give all exterior triples on fixed prefixes at length seven. This does not independently certify every placement prior to the first quotient.

From this directory on Linux, use two empty temporary directories. Omit `--record` to compare with the distributed files. `check.py` alone checks the ledgers and all deeper queries.

~~~sh
s=$(mktemp -d)
t=$(mktemp -d)
python3 -B geo.py "$s" 3 4
for p in "3 5" "3 6" "2 4" "2 5" "2 6"; do python3 -B geo.py "$s" $p --reuse || exit 1; done
python3 -B solve.py "$s" large
python3 -B density.py "$s" large
python3 -B audit.py "$s" large
python3 -B one.py "$t" 1 4
for n in 5 6 7; do python3 -B one.py "$t" 1 "$n" --reuse || exit 1; done
for n in 14 15 16 17; do
  python3 -B solve.py "$t" "$n" || exit 1
  python3 -B density.py "$t" "$n" || exit 1
  python3 -B audit.py "$t" "$n" || exit 1
done
python3 -B check.py
~~~
