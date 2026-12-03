# Lean proofs for the 246-edge classification

The formal conclusion in each terminal is **pointwise domination of slot counts**. For an arbitrary square-free pair of layers meeting any listed quota vector, some supplied word W has at least as many occupied copies in every slot. A slot consists of corresponding edges in the two layers. Domination by W allows different assignments of single edges to the layers. When the list of words is empty, the conclusion excludes the chart entirely.

## From real edges to blocking clauses

[Trit72.covers](Trit72.lean) uses the square-free predicate of Holes68.Physical on the 672 actual coordinate squares and the lower bounds in ColumnGroup71. It adds one Boolean variable for an eligible double slot, interpreted as the conjunction of the two physical edges. The two guard clauses require that a true variable implies each edge is present. Assigning the variable its actual conjunction satisfies both. A slot whose two corresponding designated edges are present cannot be double, by square-freeness.

For each W the extra clause requires a slot exceeding its occupancy in W. A vacant slot in W contributes both positive edge literals. A singly occupied slot contributes its positive double variable when eligible. A double slot contributes nothing. The lemma Trit72.excess proves that a slot with greater occupancy makes its disjunction true. Each slot appears in the physical ordering, so Trit72.outside proves that failure of domination makes the whole clause true. Thus if a graph were undominated by every word, it would satisfy every clause selected by the LRAT core, contradicting its verified refutation.

The input order alternates the two sheets for each edge in ascending lower-vertex and then direction order. The formal word uses two consecutive fields of 192 bits, each in direction order, deleting the direction bit from the lower vertex to index its 32 slots. The builder transports the sample words into this frame. In every packet Lean compares the actual signed clauses to all their interpreted physical labels in order. A core can omit unused guard and blocking clauses. The conclusion then holds for the smaller set of words associated to the retained blockers.

**Trust boundary.** This step uses native evaluation. The five final theorems report propext, Classical.choice, Lean.ofReduceBool and Quot.sound. The geometric reduction to the supplied masks and quotas, transport of words, verification of the positive fillings and enumeration of the 990,297 exact trit vectors remain in the [native checks](../README.md). The initial near spectra are restricted by the opposite side of a hypothetical profile-A graph. The theorem does not claim that every unrestricted seven-cube of this size meets those spectra.

## Terminal ledger

The incoming 3,518 masks have 33,552 distinct pointed quotas. [coverage.py](coverage.py) checks the actual ordered hole mask and quota for each index and that the packets form a disjoint cover of all those indices. Negative groups occupy the first 3,000 positions. The remaining 594 packets cover 516 further masks in grouped form and the two exceptional masks split by quota. Multiple packets can thus refer to the same mask.

| Input bank | Packets | Input words |
|---|---:|---:|
|full|2,995|0|
|tail|5|0|
|tri|512|11,085|
|tri4|4|3,918|
|two|54|8,086|
|remain|19|18,450|
|hard|5|10,088|

[coverage.json](coverage.json) hashes the ordered terminal keys, hole words, quotas, original words and formula and proof digests. The half-open index ranges in the generated theorem names partition the full ledger.

* P246_0_1497.covered
* P246_1497_2995.covered
* P246_2995_3290.covered
* P246_3290_3570.covered
* P246_3570_3594.covered

## Reproduction

Use Python 3.11+ under Linux or WSL with python-sat 1.9.dev25 and its CaDiCaL 1.9.5 engine, GCC, G++17 and Lean 4.19.0. Set LEAN to the absolute path to lean or, under WSL, lean.exe. The Windows timing wrapper uses python.exe. From this directory run

    python3 -B coverage.py
    python3 -B all.py --lean "$LEAN" --jobs 3

The default maximum number of concurrent jobs is one. Each Lean process uses one thread. The input dependencies include the native p246 data and Python sources, phase71/column/label.py, ColumnGroup71.lean, phase63/localproof/LocalCaps63.lean, phase68/h11sat/Bridge68.lean, Check68.lean and compile.py, and the project's proof/q6_recheck/drat-trim.c. The build regenerates and hashes every original CNF and DRAT, converts the latter with drat-trim, extracts the transitive core with [lr.cpp](lr.cpp), then checks the compact LRAT in Lean. All regenerations are compared with the saved input hashes. The C++ converter needs only positive hints and is outside the Lean proof's trusted code. No copy of the bulky temporary proof files is needed.

To check only the seven-case pilot, or export a full range of sources including LRATs to a new directory, use

    python3 -B build.py --lean "$LEAN"
    python3 -B build.py --batch 3570 3594 --export /new/path

In the export directory set LEAN_PATH to that directory and compile every name in modules.txt in order with lean -j1 -o NAME.olean NAME.lean. Running all.py without --lean merely checks the stored receipts, their hashes and range partition. It performs no proof replay.

## Measured costs

All 3,594 certificates passed in five empty working directories with three concurrent jobs. [all.json](all.json) records 1,284.009 CPU seconds across these jobs and 560.342 elapsed seconds. The largest individual Lean working set was 1,165,028 KiB. The combined peak was not measured. The original DRATs totalled 978,106,262 bytes and the compact LRATs 1,444,393,434 bytes. The separate [seven-case pilot](P246Pilot.json) used 34.295 CPU seconds. The index coverage check used 1.058 CPU seconds. These measurements exclude earlier geometric classifications.
