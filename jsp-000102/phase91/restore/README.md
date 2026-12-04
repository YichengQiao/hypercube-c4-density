# Restoring a pair of designated edges

Work in the [facet-2 setting](../six2/README.md). The
[opposite catalogue](../../phase90/even/README.md) contains 60
labelled all-odd bases $B$ of size 303. For each, dropping any two
of its 39 designated edges gives 741 distinct radius-two opposites
$F$. This calculation excludes the children of the two explicit
bases in [summary.json](summary.json), 1,482 opposite classes in
total. The base indices are 0 and 4, in the order of first occurrence
of their associated product families. Bits in block $i$ of the
hexadecimal edge word encode sites with coordinate $i$ deleted
from the lower endpoint. Each block has 64 bits.

## Justification

Keep the near facet $N$ fixed. Suppose some child $F$ admits 85
crossing sites. Restoring the two missing edges inside $F$ gives
$B$, which has no full square since every square is odd. Each restored
edge can create at most one full square through the cut. Dropping
one crossing site from each such square leaves at least 83 joins,
and we may drop more to reach 83. Equivalently a matching in
$B\cap N$ has size at most 45. This implication uses neither
a global upper bound of 683 nor an assumption about essential
edges of maximum matchings.

Screen the near chambers using the [earlier restrictions](../../phase82/forty/TIGHT.md)
on the **original** profile-A graph. They continue to hold since
the near facet has not changed. The current worker uses the base
as a single far label with outer quota 83 and omission allowance
45 throughout pricing, tight-neighbor tests and placement.
The near quotas 38 and 40 are unchanged. The catalogue prices on
adjacent near chambers are reused from the phase 90 radius-eight
screen for the same near spectrum. All outer prices are generated
for the restored words. The remaining
[placement argument](../../phase88/q4/README.md) applies unchanged.

## Evidence

The first six bases were screened. We chose two with relatively
small residual slack. Only those two were tested exhaustively.

| Base | After scalar prices | After neighbor test | Placements left | Worker CPU seconds |
|---:|---:|---:|---:|---:|
|0|8,909|6,373|0|20.68|
|4|8,938|7,071|0|21.91|

Both groups are split by maximum chamber deficit 1 or 2. None of
the four workers reached its per-array limit of 200 million steps.
Peak worker RSS was 468,672 KiB. Preparation and compilation for
six bases took 29.89 CPU seconds. The decision is native. It inherits
the opposite census, chamber restrictions, catalogue and matching
worker and has no new Lean certificate.

Run with the same [prerequisites](../six2/README.md).

    python3 -B replay.py
    python3 -B replay.py --full

Default replay extracts the products, checks the candidate inputs
and verifies the complete original-worker ledger for these bases.
It reads prices and placement outcomes. Full replay also regenerates
the restored prices, screens and four worker decisions. The initial
complete calculation and a separate ledger check were executed locally.
No other source is excluded by this pilot.
