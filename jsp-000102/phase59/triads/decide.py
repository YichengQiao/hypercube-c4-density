"""Generate or verify a physical refutation for each independent-shore parity class."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import time
from zipfile import ZipFile, ZIP_STORED

HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
sys.path.insert(0,str(J/"phase57/spins"))
import physical
WORDS=[list(map(int,r.split())) for r in gzip.decompress((HERE/"independent-words.txt.gz").read_bytes()).splitlines()]
physical.readrow=lambda i:WORDS[i]
def sha(data):return hashlib.sha256(data).hexdigest()
def model(i):
    word=set(WORDS[i])
    c,geom=physical.make(i,None,spins=False,roots_mode="empties")
    used={abs(l)-1 for row in c.cl for l in row if 1<=abs(l)<c.one}
    for f in physical.faces:
        if used.issuperset(f) and not word.intersection(f):
            for mask in range(16):
                if mask.bit_count()%2==0:
                    c.cl.append([-(e+1) if mask>>j&1 else e+1 for j,e in enumerate(f)])
    binary=(f"p cnf {c.n} {len(c.cl)}\n"+"".join(" ".join(map(str,r))+" 0\n" for r in c.cl)).encode()
    return c,binary

def main(discover):
    start=time.process_time()
    arc=HERE/"independent-proofs.zip"; m=HERE/"independent-decisions.json"
    result=[]
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        if discover:
            from pysat.solvers import Glucose4
        else:
            saved=json.loads(m.read_bytes())
            assert saved["archive_sha256"]==sha(arc.read_bytes())
            checker=J.parent/"proof/q6_recheck/drat-trim.c"
            sp.run(["gcc","-O2",str(checker),"-o",str(work/"check")],check=True)
        with ZipFile(arc,"w" if discover else "r",compression=ZIP_STORED) as z:
            for i,w in enumerate(WORDS):
                c,b=model(i)
                r={"row":i,"word":w,"cnf":sha(b)}
                if discover:
                    with Glucose4(bootstrap_with=c.cl,with_proof=True) as s:
                        s.conf_budget(20000)
                        v=s.solve_limited()
                        r["status"]={False:"UNSAT",None:"UNKNOWN",True:"LOCAL_SAT"}[v]
                        if v is False:
                            p=("\n".join(s.get_proof())+"\n").encode()
                            assert p.splitlines()[-1]==b"0"
                            z.writestr(f"{i}.gz",gzip.compress(p,compresslevel=4,mtime=0))
                            r["proof"]=sha(p)
                        if v is True:
                            r["assignment"]=[v for v in s.get_model() if v>0]
                else:
                    prior=saved["rows"][i]
                    assert all(prior[k]==v for k,v in r.items())
                    r=prior
                    if r["status"]=="UNSAT":
                        p=gzip.decompress(z.read(f"{i}.gz"))
                        assert sha(p)==r["proof"]
                        (work/"model.cnf").write_bytes(b); (work/"proof.drat").write_bytes(p)
                        run=sp.run([str(work/"check"),"model.cnf","proof.drat"],cwd=tmp,stdout=sp.PIPE,check=True)
                        assert b"s VERIFIED" in run.stdout
                    if r["status"]=="LOCAL_SAT":
                        pos=set(r["assignment"])
                        assert all(any((abs(v) in pos)==(v>0) for v in row) for row in c.cl)
                result.append(r)
            assert {f"{r['row']}.gz" for r in result if r["status"]=="UNSAT"}==set(z.namelist())
    if discover:
        m.write_text(json.dumps({"rows":result,"archive_sha256":sha(arc.read_bytes())},separators=(",",":"))+"\n")
    cpu=time.process_time()-start
    if os.name!="nt":
        import resource
        usage=resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu+=usage.ru_utime+usage.ru_stime
    print("statuses",dict(Counter(r["status"] for r in result)),"CPU seconds",round(cpu,3),
          "archive bytes",arc.stat().st_size)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--discover",action="store_true")
    main(ap.parse_args().discover)

