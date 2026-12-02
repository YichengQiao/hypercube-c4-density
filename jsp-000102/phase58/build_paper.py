"""Build the short paper twice in a clean directory using pdfLaTeX."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    root = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=root / "paper.pdf")
    options = parser.parse_args()
    env = dict(os.environ, SOURCE_DATE_EPOCH="1796256000", FORCE_SOURCE_DATE="1", TZ="UTC")
    with tempfile.TemporaryDirectory(prefix="cube58-paper-") as tmp:
        work = Path(tmp)
        shutil.copyfile(root / "paper.tex", work / "paper.tex")
        for _ in range(2):
            process = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"],
                cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if process.returncode:
                raise SystemExit(process.stdout.decode(errors="replace"))
        log = (work / "paper.log").read_bytes()
        for flag in (b"Overfull", b"undefined references", b"undefined citations"):
            if flag in log:
                raise SystemExit(f"Inspect LaTeX log for {flag.decode()}")
        data = (work / "paper.pdf").read_bytes()
        options.output.write_bytes(data)
        print(f"{hashlib.sha256(data).hexdigest()}  {options.output}  ({len(data):,} bytes)")


if __name__ == "__main__":
    main()
