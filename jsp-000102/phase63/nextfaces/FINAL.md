# Six fixed heavy masks and the remaining 3,258 two-period classes

Of the 542,123 two-period classes surviving the short-period obstruction, 3,258 remain after the current checks. They represent 476,403,200 labelled heavy crossing masks. No horizontal period is assumed. The current data are [the open table](remaining.json.gz) and [the overlap ledger](union.json). The source direction group, mask encoding and labelled weights use the [rank-two census](../rank2/RANK2.md).

The prior 3,731 classes form the input. We extracted all 313,404 physical five-dimensional cells, comprising 5,295 local shapes up to cube isometry. Among 88 prioritized shape/threshold tests, 53 improved upper bounds were proved. The other 35 have actual threshold witnesses. Applying the four-cell sum directly excludes 429 complete heavy-mask classes. An additional 41 signed integer certificates exclude another 41 of the 3,302 survivors. This weighted replay uses only integer arithmetic; every inequality is induced by averaging valid bounds over four physical translates. [Shape enumeration and sharp tests](README.md) · [Signed certificates](weighted.json.gz) · [Independent replay](weighted_check.py)

Separately, 11 complete fixed-heavy-mask problems were tested in the group with period weights 4,4,6. All 896 light edges remain independent Boolean variables. Six full formulas have independent C and Lean refutations. Five returned UNKNOWN. Three of the six proofs overlap previously excluded classes; the other three remove 241,920 further labelled masks. This leaves 30 of the 41 classes with these period weights that were present at the 3,731-class checkpoint. [Physical model, exact coverage, positive and negative controls and proof budgets](fullpilot/README.md)

Verification from the stage directory:

```sh
python3 -B nextfaces/replay.py
python3 -B nextfaces/weighted_check.py
python3 -B nextfaces/fullpilot/verify.py --lean /absolute/path/to/lean-4.19.0/bin/lean
python3 -B nextfaces/union.py
```

The six compressed DRAT proofs occupy 5,293,618 bytes. Discovery and initial checks used 91.40 CPU seconds; the independent C, LRAT and Lean pipeline used 34.26 CPU seconds. One proof checker reached 1,088,384 KiB. The additional weighted optimization used 18.37 CPU seconds and its independent integer replay 1.27. A separate exploratory SAT job was stopped after about 298 CPU seconds and supplied no accepted refutation. The broader input also contains period-rank-zero and period-rank-one masks. The general direction profile A and the 682/683 decision are still open.
