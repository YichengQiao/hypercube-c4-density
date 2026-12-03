"""Build the 28-board Lean certificate from an isolated temporary object directory."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import time

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", default="lean", help="path to Lean 4.19.0 or command on PATH")
args = parser.parse_args()
for line in (here / "SHA256SUMS").read_text().splitlines():
    expected, name = line.split("  ", 1)
    actual = hashlib.sha256((here / name).read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    if actual != expected:
        raise SystemExit(f"{name}: SHA-256 mismatch")
version = subprocess.check_output([args.lean, "--version"], text=True)
if "version 4.19.0" not in version:
    raise SystemExit(f"Expected Lean 4.19.0, found {version.strip()}")
print(version.strip(), flush=True)
start = time.monotonic()
with tempfile.TemporaryDirectory(prefix="keep67-") as tmp:
    env = {**os.environ, "LEAN_PATH": tmp}
    for name in ["Keep67", "Boards67"]:
        subprocess.run([args.lean, "-o", str(Path(tmp) / (name + ".olean")), "./" + name + ".lean"],
                       check=True, cwd=here, env=env)
print(f"Verified all 28 boards in {time.monotonic()-start:.3f} wall seconds.")
