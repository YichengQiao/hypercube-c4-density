"""Replay all new finite checks from a checkout. Linux/WSL, Python 3.11+, C++20."""
import argparse
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="also check the 130-edge six-cube, 28 prices and two signed LRATs")
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    jobs = [
        ("independent facet proof", "facets/audit.py", []),
        ("two-period frontier", "periods/audit.py", []),
        ("eleven-hole opposite facets", "eleven-pairs/check.py", []),
        ("446 loss orbits and rooted Q6", "global/replay.py", []),
        ("nested constructions and price audits", "construction/replay.py", []),
        ("1,237,278,720 relative placements", "construction/search.py", ["--pool"]),
        ("141 physical DRATs", "root1/replay.py", []),
        ("slack-four frontier", "root1/replay4.py", []),
    ]
    if args.lean:
        lean = str(args.lean.resolve())
        jobs.extend([
             ("rooted Q6 in Lean", "global/prescribed.py", ["--lean",lean]),
            ("retaining seed edges in two columns", "construction/Formal/replay.py", ["--lean",lean]),
            ("first signed LRAT", "root1/lean.py", ["--lean",lean]),
            ("second signed LRAT", "root1/addon/verify.py", ["--row","68962","--lean",lean]),
        ])
    rows = []
    for name, script, options in jobs:
        start = time.monotonic()
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        path = HERE / script
        out = subprocess.run([sys.executable, "-B", str(path), *options], cwd=path.parent,
            env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1"),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if out.returncode:
            raise RuntimeError(name+"\n"+out.stdout)
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
        rows.append(dict(name=name,script=script,cpu_s=round(cpu,4),wall_s=round(time.monotonic()-start,4),
            cumulative_child_peak_kib=after.ru_maxrss, stdout=out.stdout.strip()))
        print(name,rows[-1]["cpu_s"],flush=True)
    if args.receipt:
        args.receipt.write_text(json.dumps(dict(steps=rows,cpu_s=round(sum(r["cpu_s"] for r in rows),4)),indent=1)+"\n")

if __name__ == "__main__":
    main()
