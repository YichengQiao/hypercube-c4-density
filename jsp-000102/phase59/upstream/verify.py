"""Verify the supplied historical inputs and replay them in an isolated extraction."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import resource
import subprocess
import sys
import tempfile
import time

from jobs import CORE, HISTORY, DEEP53

ROOT = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_tree(inputs):
    for name, row in inputs.items():
        p = ROOT / name
        if p.stat().st_size != row["bytes"] or sha(p) != row["sha256"]:
            raise ValueError(f"input mismatch: {name}")


def accounting():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime, r.ru_maxrss


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", action="store_true", help="only the three index and adjacent-geometry commands")
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    manifest = json.loads((ROOT / "manifest.json").read_text())
    check_tree(manifest["inputs"])
    steps = CORE if args.core else CORE + HISTORY + DEEP53
    receipt = {}
    start = time.monotonic()
    own = time.process_time()
    cpu0, _ = accounting()
    with tempfile.TemporaryDirectory(prefix="cube59-build-") as builds:
        env = dict(os.environ)
        env.pop("PYTHONPATH", None)
        env.update(TMPDIR=builds, PYTHONNOUSERSITE="1", PYTHONDONTWRITEBYTECODE="1")
        for name, where, cmd in steps:
            print(f"Running {name} ...", flush=True)
            at = time.monotonic()
            before, _ = accounting()
            job = subprocess.run([sys.executable, "-B", *cmd], cwd=ROOT / "jsp-000102" / where,
                                 env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 stdin=subprocess.DEVNULL)
            if job.returncode:
                raise RuntimeError(f"{name} failed ({job.returncode}):\n" + job.stdout[-10000:].decode(errors="replace"))
            after, _ = accounting()
            lines = job.stdout.decode(errors="replace").splitlines()
            receipt[name] = {"command": [where, *cmd], "returncode": job.returncode,
                             "cpu_s": round(after - before, 3), "wall_s": round(time.monotonic() - at, 3),
                             "last_line": lines[-1][:512] if lines else ""}
            print(f"  passed, {after-before:.2f} CPU s", flush=True)
    check_tree(manifest["inputs"])
    cpu, peak = accounting()
    result = {"mode": "core" if args.core else "all", "commands": len(steps), "inputs": len(manifest["inputs"]),
              "steps": receipt, "cpu_s": round(cpu - cpu0 + time.process_time() - own, 3),
              "wall_s": round(time.monotonic() - start, 3), "max_child_rss_KiB": peak,
              "unchanged_inputs": True}
    if args.receipt:
        args.receipt.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k:v for k,v in result.items() if k != "steps"}), flush=True)


if __name__ == "__main__":
    main()

