"""Projected checks for a zero-loss addition isolated from the other 14 edits."""
from bank import *
import gzip,itertools,hashlib
def solve(t,W):
    p=sp.check_output([t/'roles14','roles'],input=b''.join(W))
    out=[]
    for d in (24,48):
        q=sp.check_output([t/'fld14','1',str(d)],input=p)
        N=M=n=0;left=[]
        for line,y in zip(p.splitlines(),q.splitlines(),strict=True):
            i,k,*v=map(int,line.split())
            j,l,c,*tail=map(int,y.split())
            assert (i,k)==(j,l)and len(v)==14+k and v[:14]==list(map(int,W[i].split()))and set(tail)<=set(v[14:])
            if tail:left.append([i,len(tail),*v[:14],*tail])
            N+=1;M+=k;n+=c
        out.append([N,M,n,sha(p),sha(q),left])
        if not left:break
        p=''.join(' '.join(map(str,v))+'\n'for v in left).encode()
    return out
def run(t,start,limit=0):
    st=cpu();n,d,_=json.loads((D/'bank.json').read_bytes())['checked'];n=n[-1][-1]
    assert sha((t/'w14').read_bytes())==d
    stop=min(n,start+limit)if limit else n
    parts=[]
    with (t/'w14').open('rb')as f:
        for _ in range(start):next(f)
        for k in range(start,stop,16384):
            w=list(itertools.islice(f,min(16384,stop-k)))
            q=solve(t,w);parts.append([k,len(w),q])
            if (k-start)%131072==0:print(k,len(w),q[0][:3],len(q[-1][-1]),cpu()-st,flush=True)
    obj=dict(checked=parts,cpu=cpu()-st,peak_kib=resource.getrusage(-1).ru_maxrss)
    p=D/f'isolated{start}-{stop}.gz'
    if '--record'in sys.argv:p.write_bytes(gzip.compress(json.dumps(obj).encode(),mtime=0))
    else:assert json.load(gzip.open(p))['checked']==parts
    print(sum(a[2][0][1]for a in parts),obj['cpu'],sum(len(a[2][-1][-1])for a in parts))
if __name__=='__main__':run(Path(sys.argv[1]),*map(int,sys.argv[2:4]))
