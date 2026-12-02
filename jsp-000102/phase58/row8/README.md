# Row 8 with the union score alone

The zero-based row 8 of the phase 56 physical ledger specifies 53 even squares in $Q_8$. Every square-free graph on at least 683 edges with this syndrome would have a score of at least 1. Exact integer maximization gives **0**. This independently rechecks one of the phase 58 corner SAT exclusions and shows which of its two inequalities suffices. The graph's direction counts and the roles of its 15 switches are unrestricted.

Let $T$ be the edges in that ledger row and $U=G\cup T$. The first inequality of `../geometry/GeneralRoots.lean` gives the required lower bound before dropping any costs. Exactly 78 squares meet $T$. Of these, 52 meet one switch, 25 meet two and one meets three. All 26 squares meeting at least two switches are retained with coefficient +1 for a full union square. Each of the 15 switches missing from $G$ has coefficient −3. The remaining terms are as follows.

| Function | Retained terms | Value in the objective |
|---|---:|---|
| Opposite edges on a union square | 10 | −1 |
| Full target square | 5 | −27 |
| Wrong target parity | 38 | −27 |
| High union degree at vertices 32, 34, 48, 50 | 4 | $-h(h+1)/2$, $h=\max(0,d_U-6)$ |
| Low union degree at vertices 33, 35, 36, 40, 49 | 5 | $-h(h+1)/2$, $h=\max(0,5-d_U)$ |

The full and parity penalties vanish on every admissible graph. The retained vertex penalties are bounded in absolute value by the true union charges, and all discarded charges are nonnegative. The score therefore remains at least 1 on such a graph. `min8.json` lists the exact physical faces and vertices. Nine is a sufficient root count. We have not proved it is the smallest achievable count, or decided whether the target inequality on its own suffices.

`tables.py` constructs the 103 factors on 104 distinct physical edges. For each eliminated edge and assignment to the remaining neighbors it takes the larger of the two scores. Each step preserves the maximum because the remaining factors do not use that edge. The chosen order has induced width 13 and examines 90,686 assignment extensions. `table.json` records the maximum, the hashes of the complete input and intermediate table streams, and an assignment attaining zero. Its score has nine full union squares and three missing switches, with all retained penalties zero. This assignment describes the 104 local edges. Separately, `control.py` constructs a **563-edge physical graph** with the given signature and zero four-cycles. Its face histogram at occupancies zero through four is `[11,680,42,1059,0]`. A 577-edge graph of the same signature has twelve four-cycles. The program checks all 1,792 squares on both inputs.

## Replay and costs

From this directory, run `python -B tables.py --solve` and `python -B control.py` with the standard library. They read the frozen conclusion and controls and check the deterministic fields. They use the graph geometry and generic max-sum elimination in `../../phase57/spins/` and the switch row in `../../phase56/ledger/remaining.txt.gz`.

The original union-only raw SAT pilot took 4,023 conflicts and 0.14 CPU seconds. Incremental SAT reduction took 1.50 CPU seconds and 27,156 total conflicts. Optional independent runs with PySAT's Glucose4 are `python -B pilot.py` and `python -B minimum.py 8`. The completed integer maximization and reconstruction of an attaining assignment took 0.28 CPU seconds. Two interrupted target-only diagnostic runs consumed roughly 95 and 27 CPU seconds respectively and did not give a verdict. The standalone integer bound uses no SAT answer.

The general physical projection has a Lean proof. The row-specific score tables, their link to this projection, and their elimination have been checked here by Python. A new kernel replay would have about 4.1 times as many assignment extensions as the 22,118 checked for row 401, which used 125.86 CPU seconds. This is a work-count comparison, not a measured Lean runtime for row 8. No row-8 Lean build was started.
