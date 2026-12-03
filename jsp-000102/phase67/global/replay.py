"""Recreate the exact physical scan and every integral orbit and cut table."""
from pathlib import Path
from subprocess import run
import argparse, sys, time
D = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", type=Path)
    args = parser.parse_args()
    start = time.perf_counter()
    for name in ("center.py", "exact.py", "verify.py", "sym.py"):
        run([sys.executable, "-B", str(D/name)], check=True, cwd=D)
    if args.lean:
        run([sys.executable, "-B", str(D/"kernel.py"), "--lean", str(args.lean.resolve())], check=True, cwd=D)
    print(f"Passed in {time.perf_counter()-start:.3f} wall seconds.")

if __name__ == "__main__":
    main()

