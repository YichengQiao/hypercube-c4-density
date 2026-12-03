"""Check block linkage and replay every deepest query with the original non-tabulated field worker."""
from pathlib import Path
import sys,gzip,json,hashlib,subprocess as sp,tempfile,resource,time
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase80/connected'))
import field
def digest(x):return hashlib.sha256(x).hexdigest()
def cpu():
    a=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+a.ru_utime+a.ru_stime
def gather(folder,work=None):
    geo=json.loads((D/folder/'geo.json').read_bytes())['data']
    if folder=='arms':
        k=json.loads((D/folder/'audit.json').read_bytes())['checked']['summary']
        geo={'all.txt':[k[0],None,0]}
    v=json.loads((D/folder/'field.json').read_bytes())['rows']
    assert len(v)==len({z['start']for z in v})
    slots=iter(v);extra=[];step=4000 if folder=='arms'else 8000
    for k,(n,h,_)in geo.items():
        if work:
            b=(work/k).read_bytes()
            assert b.count(b'\n')==n and (not h or digest(b)==h)
            words=b.splitlines()
        for i in range(0,n,step):
            t=next(slots)
            assert t['words']==min(step,n-i)
            assert t['start']==(i if folder=='arms'else k+'_'+str(i))
            if work:assert digest(b'\n'.join(words[i:i+step])+b'\n')==t['hashes'][0]
            for (j,*m),(u,r,c)in zip(t['tail'],t.get('deep',[]),strict=True):
                assert j==u and len(m)==r>0 and 0<=j<t['words']
                entry=[folder,k,i+j,m,c]
                if work:entry.append(list(map(int,words[i+j].split())))
                extra.append(entry)
    assert next(slots,None)==None
    return extra
def main():
    start=cpu()
    args=[Path(p)for p in sys.argv[1:]if not p.startswith('--')]
    assert len(args)in(0,2)
    path=D/'hardest.gz';receipt=D/'hardest.json'
    q=gather('arms',args[0] if args else None)+gather('six',args[1] if args else None)
    if not args:
        z=json.load(gzip.open(path));assert [k[:5] for k in z]==q;q=z
    assert sum(len(u[3])for u in q)==120
    if '--record'in sys.argv:
        assert args
        path.write_bytes(gzip.compress(json.dumps(q).encode(),mtime=0))
    else:assert q==json.load(gzip.open(path))
    lines=[' '.join(map(str,[j,len(m),*w,*m]))+'\n'for j,(_,_,_,m,_,w)in enumerate(q)]
    with tempfile.TemporaryDirectory()as td:
        t=Path(td)
        assert 'defects==53'in field.src
        (t/'old.cpp').write_text(field.src.replace('defects==53','defects==57'))
        sp.run(['g++','-march=native','-std=c++20','-O3',t/'old.cpp','-o',t/'old'],check=True)
        b=sp.check_output([t/'old','1','40'],input=''.join(lines).encode())
    for j,(u,l)in enumerate(zip(q,b.splitlines(),strict=True)):
        assert len(l.split())==3 and list(map(int,l.split()[:2]))==[j,len(u[3])],(j,l,u)
    x=dict(rows=len(q),fast=sum(r[4]for r in q),scalar=sum(int(l.split()[2])for l in b.splitlines()),sha=digest(b))
    if '--record'in sys.argv:receipt.write_text(json.dumps(dict(checked=x,cpu=cpu()-start),indent=1))
    else:assert json.loads(receipt.read_bytes())['checked']==x
    print(x)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    main()
