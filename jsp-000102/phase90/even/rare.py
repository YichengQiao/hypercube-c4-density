"""Check all large sheet-defect exceptions, or (high) all radius-eight exceptions."""
from pathlib import Path
import sys,struct
import radius
high='high' in sys.argv
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parents[1]/'phase88/q4'))
import search,tight
from search import *
from types import SimpleNamespace
P=Path(__file__).resolve().parent
def labels(k):
 v=gzip.decompress((P/f'pairs{k}.gz').read_bytes())
 s=gzip.decompress((P/f'sets{k}.gz').read_bytes())
 for f,raw in [(f'reverse{k}.json',v),(f'sets{k}.json',s)]:
    assert json.loads((P/f).read_text())['checked']['sha']==digest(raw)
 for line in s.splitlines():
    i,n,j,alpha,b,c,h,*joins=map(int,line.split())
    if (max(b,c)<24)!=high:continue
    if high:
       w=radius.pivot(int.from_bytes(v[48*i:48*i+24],'little'),
                      int.from_bytes(v[48*i+24:48*i+48],'little'),b,c)
       joins=[x for x in joins if 2*bool(b+c)+min((w^x).bit_count(),64-(w^x).bit_count())>=8]
    r=struct.unpack_from('<12I',v,48*i)
    for mask in joins:
       yield i,b,c,sum(w<<(64*a)for a,w in enumerate([x|y<<32 for x,y in zip(r[:6],r[6:])]+[mask]))
def main(d,k):
 t=cpu()
 G=list(labels(k))
 assert len(G)==({7:23,2:11}if high else {7:3,2:20})[k]
 F=[r[-1]for r in G]
 Q={7:(42,42,42,42,51),2:(40,42,42,44,51)}[k]
 prep.Q[k]=Q
 prep.words=lambda l:F
 for g in F:
    assert [(g>>(64*i)&(2**64-1)).bit_count()for i in range(7)]==[47,45]+[85-r for r in Q[:-1]]+[37]
 record='--record'in sys.argv
 path=P/(f'high{k}.gz' if high else f'rare{k}.gz')
 if 'pre'in sys.argv:
    pre=get(d,k)
    active,z=sieve.trial(d,k,pre)
    out=dict(labels=[list(r)for r in G],pre=pre,active=active.decode(),stats=z)
    if record:path.write_bytes(gzip.compress(json.dumps(dict(checked=out,cpu=cpu()-t)).encode(),mtime=0))
    else:assert json.load(gzip.open(path))['checked']==out
 else:
    x=json.load(gzip.open(path))['checked']
    assert x['labels']==[list(r)for r in G]
    m,b,cs,L=data(d,k,x['pre'])
    pp=[]
    for i,line in enumerate(x['active'].splitlines()):
       l,*u=map(int,line.split());assert l==i
       pp.append({j:m[j][6][2:] for j in u})
    assert len(pp)==len(F)
    p=m,b,cs,L,pp,F
    search.clusters=lambda F:(a[i:i+4]for a in clusters(F)for i in range(0,len(a),4))
    ps=search.plans(p)
    assert sorted(i for m0 in ps.values()for i in m0['ids'])==list(range(len(F)))
    print(ps,flush=True)
    if 'plans'in sys.argv:return
    summary='--summary'in sys.argv
    src=tight.source()
    if not summary:old.compile(d,src)
    tight.group()
    sweep.HERE=P
    a=SimpleNamespace(cpu=125,split=False,retry=True,limit=800000000 if 'retry'in sys.argv else 50000000,record=record,summary=summary)
    pending=[]
    for code,plan in ps.items():
       if sweep.run(d,p,plan,k*100+int(code)+1000*high,src,a,t):pending.append(int(code))
    print('open',pending)
    if not record:assert not pending
 print('cpu',cpu()-t)
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as d:main(Path(d),int(sys.argv[1]))
