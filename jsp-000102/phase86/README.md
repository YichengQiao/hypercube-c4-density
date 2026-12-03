# A forbidden facet in profile A and a conditional 681-edge bound

**yicheng qiao · 4 December 2026** · [Paper](paper.pdf) · [Source](paper.tex) · [Lean core](Standalone.lean)

## Two finite results

1. In a four-cycle-free eight-cube graph with direction counts $(88,85^7)$, no facet normal to an 85-edge axis has counts $(38,40,41,41,43,43,51)$ with 51 on the distinguished axis. Ordinary columns may occur in any order. Equivalently the intersection of any two four-cycle-free seven-cubes with the aligned complementary counts $(38,40,41,41,43,43,51)$ and $(47,45,44,44,42,42,37)$ has matching number at least 44. Hence **at most 84 joins** are possible for this pair of distributions. This conclusion covers the entire indicated facet spectrum. It does not impose that spectrum on profile A. Among the nine cases previously remaining with a 38-edge column in a 51+246 facet, eight are still open.
2. Let $D$ count coordinate squares containing an even number of edges. Let $T$ be the minimum number of changes to make every square odd. **Every four-cycle-free eight-cube graph with $D=57$ and $T\ge17$ has at most 681 edges.** This ceiling uses no direction restriction or previous bounds on other graphs. We do not claim it is sharp. Together with the external distance floor, a hypothetical graph of size 683 at $D=57$ must have $T=15$. The least directional incidence of even squares is then 5, 7, 9, 11 or 13. Every shortest repair has positive losses and at least five edits each meeting at least four even squares by [phase 85](../phase85/).

**Still open.** The conjecture of a direction with at most 84 edges is unresolved. No 683-edge graph or complete refutation of A, B or C has been produced. The [public upper bound](https://arxiv.org/abs/2611.27284v2) of 683 remains external. See the [prior version log](../phase85/sources.json), [682-edge witness checks](../phase85/witness.json) and [original witness](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json).

## Proof and verification map

* [Groups86](Groups86.lean) and [Masks86](Masks86.lean) certify all 77 stored labels, base inclusion and a separate agreeing chamber for each local price. Groups86.physicalChamber, Groups86.reconstruct and Groups86.actual interpret the stored 448-bit masks in the physical eight-cube. [Facet86](Facet86.lean) proves preservation of near and join quotas, symmetry transport given the mapping properties, and the conditional exclusion under orbit and decision premises. The previous [far census](../phase84/spectrum/REVERSE.md) is external. We check the 77 masks independently against its data in groups.py.
* [Four earlier exclusions](../phase85/q5/), the [first four new groups](links/) and the [last fifteen groups](batch/) exhaust the spectrum. The [earlier interrupted prefix](q5/) is separate from the complete runs. The native membership checks found no omitted input, no successful terminal and no unfinished row. The [second reviewer](A-audit.txt) used a separate physical edge and membership check. This checks the recorded inputs and results, without recomputing every placement. The methods and numerical counts are in the linked reports.
* [A control with two real seven-faces](pair/) attains 75 joins. Holding its 297-edge face fixed, Python independently verified a matching and an independent set of complementary sizes in each of 39,424 aligned placements. This example has 673 edges. It establishes that the new rejection is about joining the layers. It does not improve the known general lower bound.
* [Depth86.ceiling](Depth86.lean) combines directional parity and a supplied score premise. [Smaller incidences](small/) use weakened constraints and 123 C-verified DRAT proofs on 16 residual patterns. [Minimum 5](five/) and [minimum 7](seven/) use only the score. Earlier [minimum 9](../phase85/fast17/), [11 and 13](../phase85/high17/) and [radius](../phase85/radius/) tests complete the list. For 9 use the second direct repricing option. For 1 and 3 retain only the role-free phase-85 tests followed by the weaker proof here. The [small-case audit](small/AUDIT.txt) explains why no previous 683 ceiling is needed. The implication at exactly 683 and a lower distance premise is Depth86.allClosest.
* [Slack86.budget](Slack86.lean) proves an unconditional physical edit-cost inequality. At distance 15 and $D\ge57$, the sum of the degree penalty of the union, its opposite pairs and the cancellation among additions is at most $23-3r$, with $r$ deletions. Given the earlier transversal bound $r\ge5$, Slack86.deletions yields the three possible cases $r=5,6,7$ and Slack86.tiers caps $D$ respectively at 73, 67, 61.

The two finite results are computer-assisted. Complete generation, matching and pricing programs, formula translation, DRAT and the external input lemmas have **not** been certified end to end by Lean. The project contains no complete Lean UNSAT certificate for A.

## SAT and cost

[whole86.py](whole86.py) imposes the new exclusion on both sides of all seven ordinary directions and all 180 distinct permutations of the six ordinary counts. The side-1 clause uses complementary counts. The new family is invariant under the [earlier symmetry comparisons](../phase85/README.md). It adds 2,520 clauses, with a model size of 34,334 variables and about 6.58 MB per formula. The whole A pilot, $D=57$ and $D\ge59$ all returned UNKNOWN after 100,000 conflicts each. The earlier defect floor is needed. See [whole.json](whole.json).

[decision86.py](decision86.py) separately strengthens the phase-85 length-15 model at 57 defects. Split into three possible deletion counts and both parities of the heavy-direction edit count. A square pays one cancellation for at least two additions, another for four. Use the preceding $23-3r$ cap without degree or opposite-pair terms. We checked every joint physical and edit assignment on a square and the same exhaustive three-cube test as before. All six models returned UNKNOWN at 50,000 conflicts per run. See [decision.json](decision.json). There is no runtime or proof size forecast for completing a full profile. The pilots used 59.95 CPU seconds including controls.

The new facet search used 1,951.93 CPU seconds including compilation and memory retries, with at most 1,856,348 KiB peak RSS per worker. Two workers were used in parallel in some batches. Additional costs include a 236.39-second interrupted pilot, earlier phase-85 routines and [fresh component repeats](cold.json). Successful price decisions on 246,924 and 243,285 inputs were all repeated with newly compiled workers, using 529.04 and 622.64 CPU seconds. The input geometry was hash-checked and reused. See [five](five/README.md) and [seven](seven/README.md) for scalar sampling limits. Native replay of successful prices at small incidences and of all 123 DRAT proofs took 67.71 CPU seconds. No paid compute or submission.

## Reproduce

Start in this folder of tag q8-forbidden-facet-v1. The toolchain is Lean 4.19.0 commit 6caaee862e94 with the standard library only. For the single-file route, copy Standalone.lean alone into an empty folder and run `lean -j1 -DwarningAsError=true Standalone.lean`. For the full route, the build directory must initially be absent.

~~~sh
python3 -B verify86.py
python3 -B main86.py --lean lean --receipt /tmp/one86.json
python3 -B ../phase76/build76.py /tmp/full86 --lean lean --receipt /tmp/log86.json
for n in 76 77 78 79 80 81 82 83 84 85 86
do
  python3 -B ../phase$n/last$n.py /tmp/full86 --lean lean --receipt /tmp/log86.json || exit 1
done
~~~

[Core log and axioms](lean-main.json) · [Full modular build](lean-all.json) · [Short checks](checks.json) · [Inventory](release-files.json)

Lean 4.19.0 uses only its own standard library. The isolated core lists 30 kernel-checked names with standard axioms. The full log lists 334 modules and separately identifies earlier uses of native evaluation. In the recorded modular run, 328 modules were built in the clean phase-85 session. Only those module pairs listed in its log were copied to another new directory. All source hashes were checked before building the remaining six. The summed module CPU time is 1,284.25 seconds. The independent single-file build starts from an empty directory and took 194.88 seconds.

Use Python 3.11+, GCC C++20 on x86-64 with BMI2, AVX2 and POPCNT. The [pinned python-sat environment](../phase80/README.md) is needed for the whole-model controls. Replaying stored DRAT proofs only needs the included C checker. Run from this folder on Linux/WSL.

~~~sh
python3 -B check86.py
python3 -B repeat.py
python3 -B ../phase85/open17/census.py /tmp/open86
python3 -B ../phase85/open17/check.py /tmp/open86
python3 -B five/verify.py /tmp/open86 --fused
python3 -B five/long.py /tmp/open86
python3 -B seven/replay.py --words /tmp/open86/7.gz
python3 -B links/full.py
python3 -B links/second.py
python3 -B links/path.py 49
python3 -B links/path.py 4
python3 -B batch/run.py 0 2 6 7 9 23 25 29 31 33 53 55 57 59 61
mkdir -p /tmp/cnf86
python3 -B decision86.py --emit /tmp/cnf86
python3 -B whole86.py --emit /tmp/cnf86
python3 -B build_paper.py
~~~

See the [small-incidence replay](small/README.md) for its input setup and scalar commands. The short checks replay the historical 3,521-type ledger through phase66 and the original positive and negative controls. The archive includes full inputs and compressed traces to regenerate the native tests without running a search for new proofs.
