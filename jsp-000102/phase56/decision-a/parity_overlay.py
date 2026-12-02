"""Optional propagation of all 28 two-direction parity equations in the phase-43 formula."""
import argparse
import gzip
import hashlib
import itertools
import json
import sys
from pathlib import Path
from time import process_time
import model

HERE=model.HERE
OLD=HERE.parents[1]/'phase43/decision'
sys.path.insert(0,str(OLD));from ordered import markers

def produce():
    raw,old_top,old_len,_=model.overlay();_,rest=raw.split(b'\n',1)
    edge=[(x,i) for x in range(256) for i in range(8) if not x>>i&1]
    ds=markers(rest,edge);ds=list(map(set,ds))
    ctr=model.Counter(old_top);groups=[]
    for i,j in itertools.combinations(range(8),2):
        var=sorted(ds[i]&ds[j]);assert len(var)==64;groups.append(set(var))
        while len(var)>1:
            var=[ctr.gate(tuple(var[k:k+2]),False) for k in range(0,len(var),2)]
        ctr.clauses.append((var[0] if (model.PROFILE[i]+model.PROFILE[j])%2 else -var[0],))
    assert len(set.union(*groups))==1792 and sum(map(len,groups))==1792
    suffix=model.body(ctr.clauses);new_len=old_len+len(ctr.clauses)
    full=f'p cnf {ctr.top} {new_len}\n'.encode()+rest+suffix
    return full,suffix,dict(variables=ctr.top,clauses=new_len,suffix_clauses=len(ctr.clauses),
                           suffix_new_variables=ctr.top-old_top,physical_pairs=len(groups),raw_bytes=len(full),
                           source=hashlib.sha256(raw).hexdigest(),sha256=hashlib.sha256(full).hexdigest(),
                           suffix_sha256=hashlib.sha256(suffix).hexdigest())

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');ap.add_argument('--emit',type=Path);a=ap.parse_args()
    t=process_time();raw,suffix,data=produce();f=HERE/'parity-overlay.json'
    if a.record:
        (HERE/'parity-suffix.cnfpart.gz').write_bytes(gzip.compress(suffix,mtime=0))
        f.write_text(json.dumps(dict(checked=data,cpu_s=process_time()-t),indent=1)+'\n')
    else:
        assert gzip.decompress((HERE/'parity-suffix.cnfpart.gz').read_bytes())==suffix
        assert json.loads(f.read_bytes())['checked']==data
    if a.emit:a.emit.write_bytes(gzip.compress(raw,mtime=0) if a.emit.suffix=='.gz' else raw)
    print(data['variables'],data['clauses'],data['sha256'])
if __name__=='__main__':main()
