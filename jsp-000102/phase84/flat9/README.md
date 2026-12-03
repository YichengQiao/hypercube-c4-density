# Remaining flat rows at minimum nine

Assume D=55, minimum incidence nine and a 15-edge shortest repair with no vertical edit on some minimizing axis. The overlap is three. If any minimizing shore admits a repair of three edges we are in [nine](../nine/README.md). Otherwise all shore minima on all minimizing axes are at least four by copying. Choose a flat minimum axis and minimum repair with the shorter shore size n as small as possible. Then 4≤n≤7. Each of the two actual shore minima is at most eleven and hence each shore defect count is at least sixteen by the earlier [small-word tests](../../phase81/five/README.md). The two counts are even and sum to 46.

Generate both catalogues with degree bound four, exact shore defect counts and the two least common anchors as in [rest](../rest/README.md). The adapted generator accounts for all shore positions with overlap three. If another minimizing direction has a shore with three observed edits then that shore admits a three-edge repair irrespective of the vertical count there. In all other transfers, require zero vertical edits on the new minimizing axis and a strictly smaller minimum of the two observed horizontal sizes. This is the descent premise of Lower84.empty. The transfer test applies to the complete word before the final syndrome quotient. Changing the preferred direction and swapping the two banks are harmless.

The two density passes and independent quotient audit are as in [flat](../flat/README.md). 2,526,407 root-table entries give 1,432,673 terminal words and 1,392,581 distinct physical square patterns up to isometry. All 115,357,262 roles close by depth 24. Geometry, density and audit used 69.58, 2,096.35 and 101.03 CPU seconds. This excludes the remaining flat cases at nine when the separate three-edge and historical hypotheses are used. There is no restriction on edge counts by direction.

~~~sh
python3 -B geo.py /tmp/flat984
python3 -B solve.py /tmp/flat984 --two
python3 -B ../audit84.py /tmp/flat984 flat9
~~~
