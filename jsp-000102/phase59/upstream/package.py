"""Make a deterministic ZIP from SHA-pinned compiler and runtime read sets."""
from pathlib import Path
import hashlib
import json
import zipfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
GROUPS = ("core", "history", "deep")
DOCS = [
    "phase38/four-audit/README.md", "phase46/cover_audit/README.md", "phase47/geometry/README.md",
    "phase48/roles/README.md", "phase49/roles/README.md", "phase50/finite/README.md",
    "phase51/finite/README.md", "phase53/finite/README.md", "phase59/adjacent/README.md",
]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def dump(obj):
    return (json.dumps(obj, sort_keys=True, indent=2) + "\n").encode()


def main():
    contents = {}
    use = {}
    by_job = {}
    for group in GROUPS:
        reads = json.loads((HERE / f"{group}-files.json").read_text())
        by_job.update(reads["by_job"])
        for name, wanted in reads["inputs"].items():
            if name not in contents:
                contents[name] = (PROJECT / name).read_bytes()
            if digest(contents[name]) != wanted:
                raise RuntimeError(f"changed after tracing: {name}")
            use.setdefault(name, []).append(group)
    for doc in DOCS:
        name = "jsp-000102/" + doc
        contents[name] = (PROJECT / name).read_bytes()
        use.setdefault(name, []).append("historical documentation")
    inputs = {p: {"sha256": digest(blob), "bytes": len(blob), "use": use[p]} for p,blob in contents.items()}
    manifest = {"version": 1, "inputs": inputs, "files_by_command": by_job}
    contents["manifest.json"] = dump(manifest)
    for n in ["jobs.py", "verify.py", "SCOPE.md"]:
        contents[n] = (HERE/n).read_bytes()
    with zipfile.ZipFile(HERE / "support.zip", "w", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=9) as archive:
        for name, raw in sorted(contents.items()):
            entry = zipfile.ZipInfo(name, (2026,12,3,0,0,0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            method = zipfile.ZIP_STORED if name.endswith(".gz") else zipfile.ZIP_DEFLATED
            archive.writestr(entry, raw, method, compresslevel=9)
    data = (HERE/"support.zip").read_bytes()
    result = {"sha256": digest(data), "zip_bytes": len(data), "zip_members": len(contents),
              "source_files": len(inputs), "source_bytes": sum(row["bytes"] for row in inputs.values()),
              "traced_inputs": sum(any(g in row["use"] for g in GROUPS) for row in inputs.values()),
              "manifest_sha256": digest(contents["manifest.json"]),
              "driver_sha256": {n: digest(contents[n]) for n in ["jobs.py", "verify.py", "SCOPE.md"]}}
    (HERE / "release.json").write_bytes(dump(result))
    print(json.dumps(result))


if __name__ == "__main__":
    main()

