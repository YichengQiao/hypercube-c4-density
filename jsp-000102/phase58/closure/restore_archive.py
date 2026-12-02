"""Reassemble and authenticate the public byte ranges of the complete offline ZIP."""
from pathlib import Path
import hashlib,json,os,tempfile
HERE=Path(__file__).resolve().parent
EXPECTED="62ea0232534c801a197e6a352d290dcf6ea2bd5e3aba939cbc8a05417cdf5c3f"
def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""):h.update(b)
    return h.hexdigest()

def restore():
    dest=HERE/"corner-certificates.zip"
    if dest.exists():
        if digest(dest)!=EXPECTED:raise ValueError("Existing archive has an unexpected digest")
        return dest
    parts=HERE/"archive-parts"
    manifest=json.loads((parts/"manifest.json").read_bytes())
    assert manifest["sha256"]==EXPECTED
    with tempfile.NamedTemporaryFile(prefix="q8-corners-",dir=HERE,delete=False) as tmp:
        path=Path(tmp.name)
    try:
        with path.open("wb") as output:
            for i,entry in enumerate(manifest["parts"]):
                name=f"part-{i:02}.bin"
                assert name==entry["name"]
                data=(parts/name).read_bytes()
                assert len(data)==entry["bytes"] and hashlib.sha256(data).hexdigest()==entry["sha256"]
                output.write(data)
        assert path.stat().st_size==manifest["bytes"] and digest(path)==EXPECTED
        os.replace(path,dest)
    finally:path.unlink(missing_ok=True)
    return dest
if __name__=="__main__":print(restore(),EXPECTED)

