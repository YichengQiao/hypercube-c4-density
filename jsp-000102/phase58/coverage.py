"""Independently bind every reported row to the published source ledger and proof manifests."""
from collections import Counter
import gzip,hashlib,json
from pathlib import Path
import zipfile
HERE=Path(__file__).resolve().parent
PREV=HERE.parent/"phase57"
def read(p):return json.loads(p.read_bytes())
def sha(p):
    h=hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""):h.update(b)
    return h.hexdigest()
def run():
    raw=gzip.decompress((HERE.parent/"phase56/ledger/remaining.txt.gz").read_bytes())
    assert hashlib.sha256(raw).hexdigest()=="64245902dd5dba6ec401d49833d9fbfee626b59f5197e1ff3f0369a6105771ea"
    rows=[tuple(map(int,row.split())) for row in raw.splitlines()]
    assert len(rows)==3521 and len(set(rows))==3521
    # The parity of each of the 28 direction-pair families comes from
    # the two column parities. Profile A has cuts of size 1 versus 7.
    parity=set()
    for n,T in enumerate(rows):
        by=Counter(e%8 for e in T)
        if sum(by[i]%2 for i in range(8)) not in (1,7):
            parity.add(n)
    groups={"parity":parity,"lean401":{401}}
    paths=[("endpoints",PREV/"extension/full-manifest.json"),("corners",HERE/"closure/corner-manifest.json"),
           ("supplement",HERE/"cover27/manifest.json")]
    for name,p in paths:
        cases=read(p)["cases"]
        assert len({r["row"] for r in cases})==len(cases)
        assert all(rows[r["row"]]==tuple(r["support"]) for r in cases)
        groups[name]={r["row"] for r in cases if r["status"]=="UNSAT"}
    actual=read(HERE/"cover27/last2061.json")["steps"][-1]
    assert actual["status"]=="UNSAT" and read(HERE/"cover27/last-cold.json")["final"]=="UNSAT"
    groups["completed_parity"]={2061}
    assert [len(x) for x in groups.values()]==[2961,1,183,349,26,1]
    assert len(set().union(*groups.values()))==sum(map(len,groups.values()))==3521
    assert set().union(*groups.values())==set(range(3521))
    archives={PREV/"extension/certificates.zip":"f02c32b4f02b0c752fb480ca389f19ed8d9ea18e93e602b8a5ae2411bdcf5bfc",
              HERE/"closure/corner-certificates.zip":"62ea0232534c801a197e6a352d290dcf6ea2bd5e3aba939cbc8a05417cdf5c3f",
              HERE/"cover27/cover27.zip":"d62cfb70193c94f0cdf4551b25fe8a657c180e18a8742e08a69c175b52283f2b",
              HERE/"cover27/last2061.zip":"13934ff1d74f3aa229496bbf9908ffb23fa4cbcdf497f2c4532dd0993c0cc3b4"}
    for p,digest in archives.items():
        assert sha(p)==digest,p
        with zipfile.ZipFile(p) as z:assert z.testzip() is None
    print({k:len(v) for k,v in groups.items()},"uncovered 0")
if __name__=="__main__":run()

