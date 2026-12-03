# Five remaining cases for a 37-edge column in a Q8 facet

**yicheng qiao · 3 December 2026** · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean statement](Final73.lean)

The unrestricted question remains open here. With the cited bound of [Zhou et al., version 2](https://arxiv.org/abs/2611.27284v2) and the independently verified [682-edge construction](https://github.com/minamominamoto/c4free-hypercube/blob/918025df85b509c4311675e0d1ba65f26f23d98d/q8_odd_square_682.json), the interval is 682 to 683. [Source versions and retrieval time](sources.json). No global upper-bound replay in Lean or claim to have settled JSP-000102 is made.

## What is excluded

Take profile A, one heavy column of 88 and seven ordinary columns of 85. Fix an ordinary coordinate and consider either side. If it contains 51 heavy edges, each of its six ordinary columns contains at least 37. If they total 248, each contains at least 38. At exactly 37, cutting along that column must split the 13 missing heavy positions into 6 and 7. In that order the only remaining totals of the five other ordinary columns on the two pieces are

| Ordinary total on the first side | Five-column totals on the two pieces |
|---:|---|
| 246 | (102,107), (103,106), (104,105) |
| 247 | (103,107), (104,106) |

These are necessary conditions. Without a 51-edge heavy side, this test need not trigger. At 51 and minimum at least 38 the new endpoint test gives no exclusion. No conclusion for B, C or any profile with a column of size 84 or less follows. The next branch with counts (247,104,106) involves prisms of sizes 130 and 131, both now fully catalogued.

## Evidence and assumptions

The five-case deduction is `Final73.five`. Its six input hypotheses refer to actual partial cube graphs. No joins or far heavy sites must be supplied by the enumeration. Coordinate permutations, translations and a common sheet swap preserve the physical problems. Fix one piece at a time and retain all placements of the other. The computations include graphs with even squares, including examples in [near248](near248/README.md).

| Lean hypothesis | Evidence outside the deduction |
|---|---|
| `Quarter69.UpperInputs` | [Smaller cube bounds](../phase69/quarter/) |
| `Columns73.Inputs` | [246, minimum 35 or 36](near246/README.md), [247, minimum 36](near247/README.md) |
| `Small73.packingInput` | [4+9](z37/README.md) |
| `Mixed73.packingInput` | [5+8 down to all-odd column totals](split58/README.md) |
| `Odd58.packingInput` | [Remaining 5+8 counts](odd58/README.md) |
| `Terminal73.top` | [248, minimum 37](min37/README.md), [both far splits](opposite/README.md) |

The form of the refutations and the deductions for physical graphs are checked by Lean. The actual relative placements, census completeness, encoding, forest construction and translation of numerical packings into the input propositions are external. A zero in a ledger is not a proof term. The [20-module archive](near246/facet73.tar.xz) contains Lean code and physical LRAT data for 661 packets. Its conclusion is local to the listed masks and quotas. There is no global UNSAT certificate.

The [130-edge six-cube atlas](atlas/) contains all 1,311,829 native isometry classes, including 402,166 maximal classes. The binary files consist of little-endian records of eight unsigned 32-bit words, packed with gzip. The first six mark edges by the address with the direction bit removed. The last two record orbit size and presentation count. [Minima 18–20](sixwide/AUDIT.md) and [minimum 21](six21/README.md) give full generator and separate verification instructions. [Single- and multi-star exchange](stars/README.md) apply to any profile assuming the public upper bound 683.

## Rebuild from source

Work here in the cloned repository. Lean **4.19.0** uses core and Std only. Use a 64-bit machine and Python 3.11+ for the build. The same commands can be run separately in Windows and WSL using the appropriate executable. Each build directory must be new. No precompiled project modules are distributed.

~~~sh
LEAN=$(command -v lean)
t=$(mktemp -d)
python3 -B clean73.py "$t/main" --lean "$LEAN" --receipt "$t/main.json"
python3 -B last73.py "$t/main" --lean "$LEAN" --receipt "$t/main.json"
python3 -B clean73.py "$t/lrat" --lean "$LEAN" --certificate --receipt "$t/lrat.json"
python3 -B build_paper.py --output "$t/paper.pdf"
~~~

[Cold main log](lean-clean.json) includes the original witness, negative control and profile classification. [Cold LRAT log](near246/rebuild.json) includes the native checker. `#print axioms Final73.five` and `#print axioms Facet73_0_661.covered` both report `propext, Classical.choice, Lean.ofReduceBool, Quot.sound`. The explicit coverage hypotheses are separate from this list. `Q8Certificate.atLeast682` and `Q8Directions.counterexample_profile` report only `propext, Quot.sound`. The CPU times of these builds were 1,241.09 and 239.56 seconds respectively, with a peak of 4,767,960 KiB for one main compiler process. The PDF builder requires pdfLaTeX.

## Replay levels

1. `python3 -B verify73.py` checks file pins, logs, ledger alignment and coverage of mixed quota windows. It does not repeat the scans.
2. On Linux or WSL, use the pinned Python packages in [requirements.txt](requirements.txt), GCC/g++ with C++20 and BMI2. `python3 -B check73.py /tmp/check.json` checks the historical 3,521-type ledger, validates the 682-edge positive and negative controls, reproduces local computations and verifies receipts. [Executed log](public.json). This is not the complete GPU scan.
3. For matching replays use the instructions for each hypothesis in the table. Most large scans used one local NVIDIA GPU with CUDA 12.4. [Costs and exact dual-replay range](opposite/README.md). The complete 130-edge physical archive is supplied. No paid computing was used.
4. `python3 -B final/decision.py --emit /tmp/facet-cnf` regenerates the full profile-A instance in a new directory. The first 1,024 variables are physical edges. Exact threshold values extend any actual graph satisfying the derived implications. Only necessary restrictions are added. The [pilot](final/decision.json) used 167,808 variables and 1,588,436 clauses, with 80,000 conflicts requested per solver. Both answers were UNKNOWN. See also the [weaker facet pilot](decision.json) and [exchange pilot](stars/starcnf.json).

The historical 3,521 types belong to an older stage. See [phase56](../phase56/) for the scope of the previous boundary exclusions. Source hashes bind upstream dependencies through the pinned project commit. The public upper bound 683 is an additional premise for the star improvement result only.
