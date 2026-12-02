# Portable upstream reproduction for the (9,2) branch

The main archive contains the stage-53 finite ledger, both adjacent-shore geometric searches from stage 59, and the earlier inputs that they actually use. The archived [scope and dependency notes](SCOPE.md) explain which earlier geometry and physical-filter results enter the comparison. The profile-A refutations of 148 new adjacent cases and the earlier 3,521-class result have their own archives.

## Running the checks

Use Python 3.10+ on Linux or WSL, g++ supporting C++20, and x86-64 with POPCNT. There are no third-party Python dependencies. From this directory run

```sh
python3 -B replay.py --core
python3 -B replay.py
```

Each command verifies [the archive digest](release.json), extracts [support.zip](support.zip) into an empty temporary directory, clears the inherited Python module path, and rebuilds the C++ tools needed by the original workers. The first command runs three checks. The second runs nineteen, including these three. For PowerShell prefix the commands with `wsl -e`. To use the ZIP alone, unzip into a fresh directory and run `python3 -B verify.py` there. To save fresh per-step timings append `--receipt ~/cube59-upstream-cold.json` to the outer command.

[The nineteen commands](jobs.py) include every component of the stage-53 full check. The stage-50 default reindexes the 22+22 and 20+24 catalogues, physically checks the earlier terminal frontiers and replays the positive and negative controls. The stage-51 default independently regenerates 14+30 geometry and replays its terminal. Both use stored primary role frontiers. The two stage-59 joins share their canonicalization routine and compare the complete sets of physical square addresses. The older four-edge transversal theorem, the fully odd upper bound, the global repair-distance lower bound and general parameter reductions remain inherited mathematical inputs.

## Additional input for the original stage-50 and stage-51 primary calculations

[primary-extra.zip](primary-extra.zip) adds seven files to the main archive: four original word-list shards and three execution or comparison scripts. Its length is 34,526 bytes and its SHA-256 is `540dd2a0f61a44e3e60d90d59ab8beac230f7b09e3b559e0a24f31b1fb61db08`. The [separate inventory](primary-release.json) pins each file. The first command below verifies and extracts both archives, rebuilds the original 14+30 primary geometry and both role-filter depths, checks the stage-50 four-shard geometry merge and both overlap removals, and rebuilds its lower-size-four geometry. The second requests both historical full calculations, including the original stage-50 placement and role scans.

```sh
python3 -B primary.py sample
python3 -B primary.py full
```

All nineteen main commands passed in a fresh extraction, using 157.742 CPU seconds, 194.161 elapsed seconds and a maximum child peak of 235,844 KiB. In a second fresh extraction with the optional ZIP, all seven additional commands passed, using 77.890 CPU seconds, 90.355 elapsed seconds and 238,764 KiB. Together the two runs executed every subcommand of the stage-51 and stage-53 full replays. For stage 50 they recompiled and ran its terminal, overlap removals, the four-shard merge, and one primary placement group. The full original stage-50 primary placement and role-filter scans remain recorded runs. The historical full stage-50 and stage-51 receipts reported 421.983 and 73.758 single-core seconds respectively. [Main receipt](cold.json) · [Additional receipt](primary-cold.json)

## Inventory and rebuild

The 1,690,500-byte main ZIP contains 167 traced inputs and nine historical method notes, plus the manifest, a command list, the verifier and the scope statement. Its SHA-256 is `b1f44e23886987eb712f0f0d185b3391aef4178065ba346f002b07a67c07c041`. The archive-root `manifest.json` pins all 176 inputs by size and SHA-256 and provides an original read list per worker. There are 180 distinct ZIP members. Relative links in the unaltered historical notes may point to older directories outside this package.

The discovery pass used Linux `strace -f` on the original checks to capture successful reads by Python, the C++ compiler and their children. Cached bytecode reads were mapped to their Python sources. Its [core](core-files.json), [history](history-files.json) and [stage-53 primary](deep-files.json) inventories are available for inspection. In the original research checkout, `python3 -B package.py` deterministically rebuilds the main archive from the three read sets and the frozen sources. Run `python3 -B primary.py build` there to rebuild the small optional archive. Neither regeneration command is needed by recipients.

