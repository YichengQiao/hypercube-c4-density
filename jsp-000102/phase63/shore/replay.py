"""Replay the complete (1,3,4) shore release from its checked-in artifacts."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, help="Lean 4.19.0 executable")
    parser.add_argument("--workers", type=int, choices=(1, 2), default=2)
    args = parser.parse_args()
    commands = [
        ["parents.py"],
        ["catalogue.py"],
        ["control.py"],
        ["batches.py", "--workers", str(args.workers), "--lean", args.lean],
        ["summary.py"],
    ]
    for command in commands:
        subprocess.run([sys.executable, "-B", *command], cwd=HERE, check=True)


if __name__ == "__main__":
    main()

