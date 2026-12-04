# At least five horizontal changes for every cut of a potential 683-edge graph

yicheng qiao · 4 December 2026 · [Paper](paper.pdf) · [TeX](paper.tex)

For **each** cut of a square-free eight-cube graph with at least 683 edges, at least five horizontal edges in total must change to give odd occupancy on every square within both seven-dimensional faces. The crossing edges stay fixed. The proof permits any distribution of the 683 edges. It excludes no whole directional profile.

## Proof and trust boundaries

| Claim | Lean name | External step |
|---|---|---|
| At most four deletions imply at most 682 edges | Pure91.four | None |
| At most four edits at the threshold require three deletions and one insertion | Pure91.roles | None |
| The five scalar possibilities are exhaustive | Bridge91.classify | None |
| Excluding the five possibilities gives the bound | Bridge91.upper | [Local coverage, encoding and 64 forward DRAT checks](mix3/README.md) |
| At D = 59 the shortest all-odd repair has length 15 or 17 and every direction meets at least five defects | Case91.five | Previous distance bound, [radius](radius/README.md), [small incidences](zero/README.md), [last horizontal branch](tri17/README.md) |
| A four-edit repair on one face implies at least seven crossing defects if the full distance is at least 15 | Cross91.bound | None for the implication |

The numbered paper statements correspond to these Lean implications. For the mixed case, the terminal exclusion is an explicit argument to Bridge91.upper. The [proofs](mix3/proof.zip) use 50,922 bytes. An independent geometric expansion tests 2,940 labelled placements. The scalar census includes the zero-sector-parameter case, eliminated before SAT. [Second complete replay](second-check.txt). No computational result is asserted as a new Lean axiom.

## Profile A

The primary SAT trial uses the [original physical variables and coverage](../phase56/decision-a/), with a fixed heavy axis. Any heavy axis can be moved there by relabelling coordinates. The guarded cuts from earlier phases are inherited by fullA.py. There is no odd-square constraint. New conditions require minimum crossing incidence five at D = 59, and seven on an 85-edge axis with a 297-edge face having heavy count 51 and ordinary count 38. Both orientations are tested. These strengthened cuts rely on the native calculations. The small-cube control tests 875 possible count/defect queries against exhaustive enumeration.

The two surviving such 297-edge distributions are [38,40,40,42,42,44,51] and [38,40,42,42,42,42,51]. The [six2](six2/) and [six7](six7/) calculations eliminate 215 and 384 more opposite 301-edge classes. The [restoration argument](restore/) uses Join91.capacity, Join91.multi and Join91.coverTwo. A matching on common horizontal edges bounds the number of possible joins. The [final totals](base2/totals.json) combine [base2](base2/), [base7](base7/), [retry7](retry7/) and [rest7](rest7/). Earlier partial logs report the state before subsequent retries. Another 68,172 product classes and 338 extra classes closed. **95,071 opposite classes remain** across these two distributions. The rest of A is outside this census.

[The A solver](fullA.json) stopped at its 250,000-conflict budget with UNKNOWN. No witness or proof for A was obtained. B and C await a decision on A. [Phase 81](../phase81/) already covers the D = 53 subproblem including the 3,521 requested types by computational exclusion. The unrestricted problem also includes graphs with fewer than 85 edges in some direction.

## Reproduce from the tagged checkout

From **jsp-000102**, run the commands below. Lean 4.19.0 (6caaee842e94) uses only its shipped libraries. main91.py checks the compiler, reconstructs the source and builds it in an empty temporary directory. The [standalone log](lean-main.json) records every displayed axiom set. Pure91.four and Bridge91.classify print propext, Classical.choice and Quot.sound. The [modular build](lean-all.json) extends the previous verified build tree. For a fresh modular replay, use the second block.

~~~
python3 -B phase91/check91.py --recursive
python3 -B phase91/main91.py --lean lean
python3 -B phase91/build_paper.py
~~~

~~~
set -e
tool=$(which lean)
work=$(mktemp -d)
python3 -B phase76/build76.py "$work/modules" --lean "$tool" --receipt "$work/build.json"
for i in $(seq 76 91); do
  python3 -B "phase$i/last$i.py" "$work/modules" --lean "$tool" --receipt "$work/build.json"
done
~~~

For the short native proof use Linux, GCC, Python 3.11+ with python-sat==1.9.dev25, and the pinned drat-trim source in this checkout. No solver is needed for the 64 formula replays. Generation of the sequential counter clauses still requires PySAT. The longer enumeration replays are separate and described in their respective folders. Check91 only checks hashes and accounting.

~~~
python3 -B phase91/mix3/controls.py
python3 -B phase91/mix3/replay.py
python3 -B phase91/fullA.py
python3 -B phase66/native.py
~~~

## Local cost and scope

| Selected operation | CPU seconds |
|---|---:|
| Final standalone Lean build | 270.70 |
| Mixed-case cold and second DRAT checks | 8.63 + 8.49 |
| A trial including setup | 13.72 |
| Distance-six tests in A | about 1,090 |
| Restored-source placement and preparation | over 5,000 |
| Radius replay | about 627 |
| Zero-loss checks | 1,141 |
| Three crossings, flat length 15, decisions | 391 |
| Three crossings, flat length 17, discovery | about 1,300 |

These are selected timings from separate local runs, excluding some setup, retries, audits and exploratory work. Peak final standalone memory was 3,395,740 KiB. No paid computing was used. A full A proof length cannot be estimated from this short trial. At D = 59, minimum incidence 5, 7, 9, 11 or 13 remains. Larger odd D and the presence of a direction of size at most 84 remain open.

[Independent controls](controls.json) recheck the [previously published witness](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json) and malformed or cyclic inputs. See the [source versions](sources.json) and [reported upper bound](https://arxiv.org/abs/2611.27284v2). The upper bound is cited and has no complete Lean import here. These results concern finite dimension eight only.
