# Restoration pilot for the even spectrum with four 42 columns

In the [index 7 setting](../six7/README.md), keep the facet with 246 ordinary edges and 51 distinguished edges fixed. Consider an opposite whose unique closest all-odd labelling has 303 edges and is at distance two. The [preceding census](../../phase90/even/README.md) gives 32 bases in the normalized frames. Every pair of omitted distinguished edges gives one of the 741 distinct children of each base. The compressed input includes all 32 base words in the order returned by [products(7)](../restore/try2.py).

Apply the [restoration argument](../restore/README.md). If a child admitted 85 outer joins, the base would admit at least 83 with the same near graph, since each restored edge can introduce at most one square across the cut. The restored opposite is free of full squares because it is all-odd. Therefore the total matching cost for outer conflicts may be at most 45. All four chamber prices, the adjacent-chamber screen, the bounds involving three tight chambers and the last physical placement tests use this larger allowance. The near links still require 38 and 40 sites. Since the near graph would come from the **original** profile-A graph, the [6+7 split restriction](../../phase83/loose/README.md) also applies. It uses the fact that all six ordinary counts are even. In the chamber order with the 38 bit varying fastest, chambers 0 and 2 give one prism, and 1 and 3 the other.

**Result.** This pilot excludes every child of bases 2, 8, 10, 12 and 27, a total of 3,705 distinct radius-two opposites. Following the distance-six exclusion this leaves 59,119 opposite classes in the even spectrum 7. The 27 other restored bases are unresolved here.

Among the original 29,064 quota arrays per base there are 754,824 base-array pairs after scalar prices, 613,146 after tight-neighbor tests, and 546,675 after requiring the 6+7 split. These totals cover all 32 bases. Complete placement tests excluded all 68,665 arrays of the five credited bases. [summary.json](summary.json) lists their words, decision counts, resource usage, and the uncredited IDs. The decision is computational and inherits the original extremal catalogues, near projection bounds and physical matching worker. It uses no assumption on the maximum size of the unrestricted eight-cube graph. No new Lean certificate is supplied.

Pricing, screening and planning took 43.15 local CPU seconds. Four worker invocations took 51.44, 59.54, 38.89 and 99.15 CPU seconds including setup, totalling about 292.17 seconds with the price stage. The last invocation also attempted source 6. Its initial batch ran out of the allowed 2,350 MiB address space and the retry hit the CPU limit. Neither attempt produced a credited row. These two attempts cost 35.73 CPU seconds together and reached 1,842,744 KiB RSS. Other uncredited sources were not tried beyond screening. For future trials, split by the location of the deficit-two chamber as for source 12. Larger sources may need finer subdivisions by that chamber's quota.

## Replay

Use Linux or WSL with the previous project phases, Python 3 and, for full replay, GCC with x86-64 AVX2 and BMI2.

    python3 -B replay.py
    python3 -B replay.py --full

The default computes the set of product families and the required arrays per tested base, checks the archived input and source hashes, and compares statuses against the summary. It trusts the price, screen and placement records. Full replay regenerates the base prices and screens and runs every archived batch with the recorded cap. It does not attempt additional bases. Both commands are read-only.

[plans.json](plans.json) ranks all bases by a heuristic count of slack assignments before the 6+7 filter. Each row gives ID, number of arrays, maximum slack, and two totals of \(\binom{s+4}{4}\) for arrays with maximum chamber deficit one or two, respectively. Here \(s\) is 45 minus the sum of four scalar prices. This estimate is only for choosing which bases to compute. Run `python3 -B prices.py plans` to check it from the stored tables.
