# Direct Lean checks at all physical sites of the five 4,4,8 tariffs

For every chart, the Lean calculation reads each original tariff as explicit
signed face placements and integer multipliers. It scores all **7,683**
allowed pairs of an actual even vertex and an eight-bit omitted-axis mask,
then compares each score with the bound at that vertex and verifies that
some allowed mask attains it. The five modules together check 38,415
such entries. They evaluate ordinary signed integers, without digit packing.

| Chart | Complete upper theorem | Complete attainment theorem | Required score | Maximum sum |
|---|---|---|---:|---:|
| 01 | `Direct448.T01.every_upper` | `Direct448.T01.every_max` | 1,424,281 | 1,415,136 |
| 10 | `Direct448.T10.every_upper` | `Direct448.T10.every_max` | −1,462,905 | −1,468,330 |
| 13 | `Direct448.T13.every_upper` | `Direct448.T13.every_max` | 1,282,173 | 1,281,202 |
| 22 | `Direct448.T22.every_upper` | `Direct448.T22.every_max` | 411,719 | 406,706 |
| 31 | `Direct448.T31.every_upper` | `Direct448.T31.every_max` | 2,273,772 | 2,262,678 |

`Direct448.ordinary_eq` proves ordinary integer scoring equals the
underlying physical definition `StarPrice66.direct`. At each vertex it
collects exactly those raw placement weights that contain that vertex;
all grouped placements share a row type and its axis mask, so they share
the star feature. The rest of the calculation multiplies the resulting
local weights by the physical star features and sums them.

For a row `(v,b)` of the diagram of 128 even vertices and their bounds,
`every_upper` quantifies over every admissible omitted-axis word w and
asserts `StarPrice66.direct groups v w ≤ b`. The theorem
`every_max` asserts that an allowed word at v reaches b.
The kernel checks the general bridges in `Direct448.lean`.
The finite speedup relies on **Lean.ofReduceBool**.
For each of the five charts, `all_sites` and `totals` report
`[propext, Lean.ofReduceBool]`; `every_upper` and `every_max`
report `[propext, Lean.ofReduceBool, Quot.sound]`. Separate
ordinary-integer native verification of all five tariffs and the
previous packed, pure-kernel chart-31 check are in `../audit448`.
The derivation of the five charts from a physical graph remains the
separate signed-face argument.

## Source reproduction

`Raw01.lean`, `Raw10.lean`, `Raw13.lean`, `Raw22.lean` and
`Raw31.lean` are the complete human-readable Lean sources actually
compiled. The only data dependencies are the five original
`../global/price-*.json` and the labelled-site ceilings in
`../audit448/FiveTotals66.lean`. The Lean definitions of the physical
eight-bit stars and right-hand sides are in `../audit448/StarPrice66.lean`.
`sources.json` pins all fourteen required files. Run

~~~sh
python -B run.py --locks
python -B run.py --lean /absolute/path/to/lean
python -B run.py --lean /absolute/path/to/lean --chart 22
~~~

The lock check re-renders the five source files and compares them byte for
byte. The first Lean command checks charts 31, 01, 10 and 13 in an empty
temporary directory; the second checks 22 separately. Each run uses one
Lean worker. Omitting --budget allows the check to finish on slower machines. With an explicit budget the runner terminates the current process on timeout.
Individual charts can also be replayed with `--chart 01`, for example,
on slow machines. `--emit 22` renders its original source to stdout.

On Windows with Lean 4.19.0, the first, 38-wall-second run verified
31, 01, 10 and 13. The hard deadline stopped its first attempt at 22
after 3.000 CPU seconds; that attempt remains recorded.
This batch used 37.859 CPU seconds, 38.051 wall seconds and 334,596 KiB
peak memory. A separately approved clean build of 22, including both shared
Lean modules, passed in 9.750 CPU seconds, 9.880 wall seconds and
328,680 KiB peak memory. The two receipts are `lean.json` and
`lean-22.json`. The compiled module hashes in the successful records
match the five stored sources.
