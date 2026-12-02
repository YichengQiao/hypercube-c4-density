"""Rebuild the selected upstream checks from a fresh temporary extraction; Linux/WSL."""
from pathlib import Path
from pathlib import PurePosixPath
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", action="store_true")
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    archive = HERE / "support.zip"
    meta = json.loads((HERE / "release.json").read_text())
    actual = hashlib.sha256(archive.read_bytes()).hexdigest()
    if actual != meta["sha256"] or archive.stat().st_size != meta["zip_bytes"]:
        raise ValueError("historical support archive differs from release")
    with tempfile.TemporaryDirectory(prefix="cube59-upstream-") as tmp:
        root = Path(tmp)
        with zipfile.ZipFile(archive) as opened:
            names = opened.namelist()
            if len(names) != len(set(names)) or len(names) != meta["zip_members"]:
                raise ValueError("duplicate or missing archive entry")
            for name in names:
                path = PurePosixPath(name)
                if path.is_absolute() or ".." in path.parts or "\\" in name:
                    raise ValueError(f"unsafe archive entry {name!r}")
            manifest = opened.read("manifest.json")
            if hashlib.sha256(manifest).hexdigest() != meta["manifest_sha256"]:
                raise ValueError("manifest differs from release")
            want = set(json.loads(manifest)["inputs"]) | {"manifest.json", *meta["driver_sha256"]}
            if set(names) != want:
                raise ValueError("ZIP and input inventory differ")
            for name, expected in meta["driver_sha256"].items():
                if hashlib.sha256(opened.read(name)).hexdigest() != expected:
                    raise ValueError(f"unexpected driver {name}")
            opened.extractall(root)
        file = root / ".result.json"
        env = dict(os.environ)
        env.pop("PYTHONPATH", None)
        env["PYTHONNOUSERSITE"] = "1"
        cmd = [sys.executable, "-B", "verify.py", "--receipt", str(file)]
        if args.core:
            cmd.append("--core")
        subprocess.run(cmd, cwd=root, env=env, check=True)
        res = json.loads(file.read_text())
        res.update(fresh_extraction=True, archive_sha256=actual, zip_members=len(names))
        if args.receipt:
            args.receipt.write_text(json.dumps(res, indent=2) + "\n")


if __name__ == "__main__":
    main()

