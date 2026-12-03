"""Compute fixed-near projections for all oriented 300-edge roots."""
import argparse,collections,functools,gzip,hashlib,json,subprocess,tempfile,time
from pathlib import Path
from price import near_faces,geometry,CAP,P,J
@functools.cache
def view(ds,b):
    coords=ds[:-1];k=len(coords)
    pts=[b+sum((x>>i&1)<<d for i,d in enumerate(coords)) for x in range(1<<k)]
    return [(pts[x],pts[y]) for x in range(1<<k) for y in range(x+1,1<<k) if (x^y).bit_count()==1]
def section(M,ds,b):
    return sum(1<<i for i,e in enumerate(view(ds,b)) if e in M)
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');a=p.parse_args()
    allrows=geometry()[1];sets={k:set() for k in (3,4,5)}
    for M in near_faces():
        for n,es,ds,b in allrows:
            if ds[-1]==7 and n in (4,5,6) and es:sets[n-1].add(section(M,ds,b))
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp);exe=t/'price'
        subprocess.run(['g++','-O3','-std=c++20',P/'local.cpp','-o',exe],check=True,capture_output=True)
        results={}
        for d in (3,4):
            out=subprocess.check_output([exe,str(d)],input=''.join(f'{m}\n' for m in sorted(sets[d])),text=True)
            results[d]=[list(map(int,ln.split())) for ln in out.splitlines()]
        file=P/'prices.json.gz';raw=json.dumps(results,separators=(',',':')).encode()
        if a.record:file.write_bytes(gzip.compress(raw,mtime=0))
        else:assert gzip.decompress(file.read_bytes())==raw
        print('labelled sections',[(d,len(sets[d])) for d in sets],
              'conditional total range',[(k,min(m.bit_count()+v for m,v in vals),max(m.bit_count()+v for m,v in vals)) for k,vals in results.items()])
if __name__=='__main__':main()
