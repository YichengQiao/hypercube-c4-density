"""Enumerate actual 130 sheets, allowing every spectrum needed at minimum 37."""
from pathlib import Path
import sys,gzip,json,hashlib,itertools,collections,subprocess,tempfile
D=Path(__file__).resolve().parent
R=D.parent/'near247';J=D.parents[1]
sys.path.insert(0,str(R))
from six import board,instance,pack,cpu
def read(p):return json.loads(gzip.decompress(p.read_bytes()))
def masks():
    raw=read(D.parent/'near248/near37.json.gz')['checked']['rows']
    assert len(raw)==2425
    images={};options=collections.defaultdict(set);maps=[]
    for w,_,*v in raw:
        d=v.index(37);del v[d]
        sections=[sum(1<<x for x in range(32) if w>>(x%2**d+(x//2**d<<(d+1))+(s<<d))&1)for s in (0,1)]
        lo,hi=sorted(sections,key=int.bit_count)
        assert (lo.bit_count(),hi.bit_count())==(6,7)
        if lo not in images:
            pts=[z for z in range(32)if (lo>>z)&1]
            for p in itertools.permutations(range(5)):
                dest=[sum(((x>>i)&1)<<p[i] for i in range(5))for x in pts]
                for y in range(32):images.setdefault(sum(1<<(t^y)for t in dest),(lo,p,y))
        r,p,y=images[lo]
        def push(k):
            return sum(1<<sum((((x^y)>>j)&1)<<t for t,j in enumerate(p))for x in range(32)if k>>x&1)
        assert push(lo)==r
        q=tuple(v[t]for t in p);maps.append([r,push(hi),*q])
        for j in range(5):
            z=tuple(q[k]-21-2*(j==k)for k in range(5))
            if max(z)<=22:options[r].add(z)
    return dict(options),maps
def high():
    gs=[r[:6]for r in read(J/'phase64/census/atlas132.json.gz')['graphs'] if 25 in [s.bit_count()for s in r[:6]]]
    assert len(gs)==4 and all(sorted(s.bit_count()for s in r)==[21]*4+[23,25]for r in gs)
    return gs
def run():
    t=cpu();qs,maps=masks();print(len(qs),len(maps),flush=True)
    high()
    path=D/'low.json.gz';rec='--record'in sys.argv
    lock=None if rec else read(path)
    rows=[];stats={}
    with tempfile.TemporaryDirectory()as td:
        w=Path(td);subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',w/'chk'],check=True,capture_output=True)
        for h,v in sorted(qs.items()):
            entry,a=board(w,h,v,None if rec else lock['proof'][str(h)])
            stats[str(h)]=entry;rows+=a
    ck=dict(rows=rows,maps=maps)
    z=dict(checked=ck,proof=stats,cpu_s=cpu()-t)
    if rec:path.write_bytes(gzip.compress(json.dumps(z,separators=(',',':')).encode(),compresslevel=4,mtime=0))
    else:assert ck==lock['checked']
    print(len(rows),cpu()-t)
if __name__=='__main__':run()
