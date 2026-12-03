"""Physical signed six-face histogram and signed absence-count tests on all pair fillings."""
from itertools import combinations
from collections import Counter
from pathlib import Path
from functools import cache
from tempfile import TemporaryDirectory
import subprocess, math,sys,json,time,hashlib
import match, support, boards446
D=Path(__file__).resolve().parent
E=[(u,v) for u,v in combinations(range(16),2) if u//2!=v//2]
B=[(sum(((x>>(u//2))&1)==u%2 and ((x>>(v//2))&1)==v%2 for x in boards446.ROOT)) for u,v in E]
IX={p:i for i,p in enumerate(E)}
axis=[tuple(i for i,p in enumerate(E) if u in p) for u in range(16)]
pair=[tuple(i for i,(u,v) in enumerate(E) if u//2==j and v//2==k) for j,k in combinations(range(8),2)]
@cache
def eb(k,r,x):
    vals=[sum((3+i)*c for i,c in enumerate(row)) for row in support.records6(k,r) if row[-1]==k+x]
    return (min(vals),max(vals)) if vals else (1000,-1000)
def main(record):
    rows=match.cases()
    data=str(len(rows))+'\n'+'\n'.join(' '.join(map(str,(*m,*c))) for i,m,w,n,c in rows)+'\n'
    with TemporaryDirectory() as td:
        exe=Path(td)/'b'
        subprocess.run(['g++','-std=c++20','-O3',str(D/'bmatch.cpp'),'-o',str(exe)],check=True)
        out=subprocess.check_output([exe,'10000','dump'],input=data.encode()).splitlines()
    rep=[];left=[];ff=[0]*5;one=[];hist=Counter()
    for i,(g,m,w,n,cap) in enumerate(rows):
        r=Counter(w);loss=[r[u*16+v] for u,v in E]
        L=[sum(loss[j] for j in idx) for idx in axis]
        count=[0]*5;seen=set();cases=[];fake={}
        for line in out[sum(q[-1]+1 for q in rep):]:
            if len(line)!=112:break
            assert line not in seen;seen.add(line)
            x=list(b-48 for b in line)
            assert all(sum(x[j] for j in idx)==m[u] for u,idx in enumerate(axis))
            assert all(0<=a<=k%2+2*b for a,k,b in zip(x,B,loss))
            count[0]+=1
            ebounds=[eb(k,r,a) for a,k,r in zip(x,B,loss)]
            if any(lo>hi for lo,hi in ebounds):continue
            count[1]+=1
            upper=[hi for lo,hi in ebounds];lower=[lo for lo,hi in ebounds]
            # Every pair of normals partitions all edges except their own directions.
            if any(not sum(lower[j] for j in ix)<=683-170-3*int(0 in (a,b))<=sum(upper[j] for j in ix)
                   for (a,b),ix in zip(combinations(range(8),2),pair)):continue
            count[2]+=1
            def face(u):
                k=sum((x>>(u//2)&1)==(u%2) for x in boards446.ROOT)
                odd=sum(B[j]%2 for j in axis[u])
                v,mod=divmod(4888-37*k-odd-2*L[u]-10*m[u],16)
                assert mod==0
                return v
            if any(not sum(lower[j] for j in ix)<=6*face(u)<=sum(upper[j] for j in ix) for u,ix in enumerate(axis)):continue
            count[3]+=1;cases.append(line.decode())
        assert count[0] and count[0]<10000
        rep.append([i,g,*count,count[0]]);ff=[a+b for a,b in zip(ff,count)]
        if cases:left.append([i,g,w,cases])
        hist[g,int(bool(cases))]+=1
    result=dict(symmetric_products=ff,orbits=[[*k,n] for k,n in sorted(hist.items())],rep=rep)
    print(ff,result['orbits'])
    import gzip
    raw=json.dumps(left,separators=(',',':')).encode()
    result['table_sha']=hashlib.sha256(raw).hexdigest()
    if record:
        (D/'exact.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
        (D/'exact-pairs.json.gz').write_bytes(gzip.compress(raw,mtime=0))
    else:
        assert json.loads((D/'exact.json').read_bytes())==result
        assert gzip.decompress((D/'exact-pairs.json.gz').read_bytes())==raw
if __name__=='__main__':main('--record' in sys.argv)

