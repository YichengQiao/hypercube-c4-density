"""Check the Q8 graph model, the public witness, and the 683-edge reduction."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODULES = ("WitnessData", "CubeGeometry", "Certificate", "Thinning", "BitBridge", "Main")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    args = parser.parse_args()
    version = subprocess.check_output([args.lean, "--version"], text=True)
    if "version 4.19.0," not in version:
        parser.error("Lean 4.19.0 is required")
    print(version.strip(), flush=True)
    subprocess.run([sys.executable, "-B", HERE / "generate_witness.py", "--check"], check=True)
    with TemporaryDirectory(prefix="q8-lean-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for name in MODULES:
            print(f"Checking {name}", flush=True)
            subprocess.run([args.lean, "-j1", "-DwarningAsError=true", "--root="+str(HERE),
                            "-o", str(Path(tmp) / (name+".olean")), str(HERE / (name+".lean"))],
                           check=True, env=env)


if __name__ == "__main__":
    main()
