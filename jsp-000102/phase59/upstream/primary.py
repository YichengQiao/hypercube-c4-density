"""Optional extra upstream inputs for the original stage-50/51 primary runs."""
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
import zipfile

HERE = Path(__file__).resolve().parent
PREFIX = "jsp-000102/"
EXTRA = [PREFIX+"phase50/finite/"+n for n in [
    "six.py", "overlap.py", "g9-20-k6-s4-r.txt.gz", "g9-20-k6-s4-o1-r.txt.gz",
    "g9-20-k6-s4-o2-r.txt.gz", "g9-20-k6-s4-o3-r.txt.gz"]] + [PREFIX+"phase51/finite/slice.py"]


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def build():
    src = HERE.parents[2]
    archive = HERE/"primary-extra.zip"
    files = {}
    with zipfile.ZipFile(archive, "w") as z:
        for n in sorted(EXTRA):
            blob = (src/n).read_bytes()
            files[n] = sha(blob)
            entry = zipfile.ZipInfo(n, (2026,12,3,0,0,0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            z.writestr(entry, blob, zipfile.ZIP_STORED if n.endswith(".gz") else zipfile.ZIP_DEFLATED,
                       compresslevel=9)
    obj = {"files": files, "zip_bytes": archive.stat().st_size, "sha256": sha(archive.read_bytes())}
    (HERE/"primary-release.json").write_text(json.dumps(obj, indent=2)+"\n")


def run(mode, receipt):
    if mode == "sample":
        commands = [("phase50/finite", ["six.py"]), ("phase50/finite", ["overlap.py", "low"]),
                    ("phase50/finite", ["overlap.py", "all"]), ("phase50/finite", ["geometry.py","9","20","--k","4"]),
                    ("phase51/finite", ["slice.py","14"]),
                    ("phase51/finite", ["density.py","screen","14","--depth","10"]),
                    ("phase51/finite", ["density.py","screen","14","--depth","22","--previous","10"])]
    else:
        commands = [(f"phase{stage}/finite", ["replay.py","--full"]) for stage in [50,51]]
    t0=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="cube59-primary-") as loc:
        dest=Path(loc)
        for path,meta in [("support.zip","release.json"),("primary-extra.zip","primary-release.json")]:
            archive=HERE/path
            info=json.loads((HERE/meta).read_text())
            assert sha(archive.read_bytes())==info["sha256"]
            with zipfile.ZipFile(archive) as z:
                names=z.namelist()
                assert len(names)==len(set(names))
                if "files" in info:
                    assert set(names)==set(EXTRA)==set(info["files"])
                    for n in names:
                        assert sha(z.read(n))==info["files"][n] and not (dest/n).exists()
                z.extractall(dest)
        env=dict(os.environ)
        env.pop("PYTHONPATH",None)
        env["PYTHONNOUSERSITE"]="1"
        rows=[]
        baseline=resource.getrusage(resource.RUSAGE_CHILDREN)
        for sub,args in commands:
            print(sub,*args,flush=True)
            st=time.monotonic()
            before=resource.getrusage(resource.RUSAGE_CHILDREN)
            cp=subprocess.run([sys.executable,"-B",*args],cwd=dest/PREFIX/sub,env=env,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL)
            final=resource.getrusage(resource.RUSAGE_CHILDREN)
            if cp.returncode:raise RuntimeError(cp.stdout.decode(errors="replace")[-6000:])
            rows.append(dict(directory=sub,command=args,result=cp.returncode,
                             cpu_s=round(sum(final[:2])-sum(before[:2]),3),wall_s=round(time.monotonic()-st,3)))
        result={"mode":mode,"steps":rows,"cpu_s":round(sum(final[:2])-sum(baseline[:2]),3),
                "wall_s":round(time.monotonic()-t0,3),"max_child_rss_KiB":final.ru_maxrss,
                "support_sha256":sha((HERE/"support.zip").read_bytes()),
                "extra_sha256":sha((HERE/"primary-extra.zip").read_bytes())}
        print(json.dumps(result),flush=True)
        if receipt:receipt.write_text(json.dumps(result,indent=2)+"\n")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=["build","sample","full"])
    p.add_argument("--receipt",type=Path)
    a=p.parse_args()
    if a.mode=="build":build()
    else:run(a.mode,a.receipt)

