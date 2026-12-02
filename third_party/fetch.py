"""Install pinned upstream inputs in a local cube8-c4 work tree; Python 3.11+."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import tempfile
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent


def verified(path, row):
    if not path.is_file() or path.stat().st_size != row["bytes"]:
        return False
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest() == row["sha256"]


def install(root, row, check_only):
    rel = PurePosixPath(row["path"])
    if rel.is_absolute() or ".." in rel.parts or "\\" in row["path"]:
        raise ValueError(f"Invalid destination {rel}")
    target = (root / rel).resolve()
    if not target.is_relative_to(root):
        raise ValueError(f"Destination outside work tree: {rel}")
    if target.exists():
        if verified(target, row):
            return "verified"
        raise ValueError(f"Existing file differs from the pinned bytes: {target}")
    if check_only:
        raise FileNotFoundError(target)
    target.parent.mkdir(parents=True, exist_ok=True)
    request = Request(row["url"], headers={"User-Agent": "cube8-c4-evidence-replay/1"})
    if not row["url"].startswith("https://"):
        raise ValueError(row["url"])
    temp = None
    try:
        with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as stream:
            temp = Path(stream.name)
            with urlopen(request, timeout=90) as response:
                total = 0
                while chunk := response.read(1024*1024):
                    total += len(chunk)
                    if total > row["bytes"]:
                        raise ValueError(f"Response exceeds pinned size: {rel}")
                    stream.write(chunk)
        if not verified(temp, row):
            raise ValueError(f"Upstream size or SHA-256 differs: {rel}")
        # An atomic no-clobber publish also handles concurrent fetch processes.
        try:
            os.link(temp, target)
        except FileExistsError:
            if not verified(target, row):
                raise
        return "fetched"
    finally:
        if temp is not None:
            temp.unlink(missing_ok=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, required=True, help="cube8-c4 project root")
    ap.add_argument("--group", choices=("density", "seeds", "all"), default="density")
    ap.add_argument("--check", action="store_true", help="only verify bytes already present, offline")
    ap.add_argument("--list", action="store_true", help="print selected files and sizes")
    args = ap.parse_args()
    rows = json.loads((HERE / "sources.json").read_bytes())["sources"]
    if len({r["path"] for r in rows}) != len(rows):
        raise ValueError("Repeated destination")
    selected = [r for r in rows if args.group in ("all", r["group"])]
    root = args.root.resolve()
    for row in selected:
        if args.list:
            print(row["bytes"], row["path"])
        else:
            print(install(root, row, args.check), row["path"], flush=True)
    print(f"{len(selected)} files, {sum(r['bytes'] for r in selected):,} bytes")


if __name__ == "__main__":
    main()
