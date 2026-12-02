# Portable evidence replay

From the public checkout, the following command fetches pinned inputs from the authors, reconstructs the two mixed-provenance tables locally, verifies 145 required file digests, and runs all 16 stage-55 mathematical commands. The checkout uses Python 3.11 or later on Linux or WSL, NumPy, a C++20 compiler named g++ with BMI2 support, and Lean 4.19.0. The public replay was tested with Python 3.12.3 and NumPy 2.4.4. The finite-only suite requires Python and g++, and uses only the seed download group.

```sh
python3 -B tools/reproduce.py replay --suite all --fetch --lean /path/to/lean
python3 -B tools/reproduce.py replay --suite finite --fetch
```

Use `--suite density` for the other 15 commands including the Lean kernel check. To fetch once before going offline, run `python3 -B tools/reproduce.py prepare --suite all --fetch`. Then use `python3 -B tools/reproduce.py check` or `python3 -B tools/reproduce.py replay --lean /path/to/lean`. The checkout contains the local mathematical dependencies and requires no historical supplement ZIPs. The original 682-edge certificate also has a standalone checking program. [Paper and verification scope](../paper/paper.md) · [Pinned author inputs](../third_party/sources.json)

## Provenance and validation

The runtime manifest covers 121 team outputs, 22 third-party density inputs, and two files generated from the public inputs. The 22 author files account for 154,033,382 installed bytes. The seed download group includes nine more files. The manifest results came from tracing the Python/C++ suite, inspecting the finite and Lean programs, and testing an empty release tree. System packages and compiled executables are installed separately. [Runtime manifest](stage55-files.json)

The 894-entry star catalogue restores five labelled inputs from published edge lists and 27 from explicitly specified facets of three published nine-dimensional graphs. Each other recipe consists of a canonical vertex switch relative to the pinned seven-index seed and a list of residual edges. Each residual list contains at most 18 edges. Reconstruction must match the SHA-256 of the complete uncompressed original catalogue. The compressed envelope may differ across Python and zlib versions. The 192-row scoring catalogue uses the author archive for the physical masks, thresholds and rooted penalties and attaches one exact team recovery price per sorted row. Its reconstructed bytes must match the pinned digest. [Seed recipes](seed-recipes.json) · [Recovery prices](recovery-prices.json)

When assembling a new checkout from the source research project, use `python3 -B tools/reproduce.py export --source /path/to/cube8-c4`. This maintainer command reads the explicit 121-file allowlist, verifies source digests before writing, and refuses to replace a conflicting checkout file. Download and reconstruction use separate commands. Neither the exporter nor normal mathematical replay requires repository credentials.
