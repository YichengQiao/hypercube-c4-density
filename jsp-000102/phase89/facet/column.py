"""Four independent-site sets coupled by physical three-edge exclusions."""
from bound import *
import runpy
sys.path.insert(0,str(HERE))
physical_edges=runpy.run_path(str(HERE/'finish.py'))['physical_edges']
from build import pack
def info(k,d,begin,end,keys=None):
 def ck(name):return json.load(gzip.open(HERE/name))['checked']
 f=ck(f'active{k}.gz');B,groups=f['book'],f['groups']
 single=ck(f'single{k}.gz')
 cases=ck(f'repeat{k}.gz')['live']
 high=defaultdict(list)
 F=physical(k)
 @lru_cache(None)
 def encode(g,q):return pack(physical_edges(g,q),6)
 for n,line in enumerate(single['raw'].splitlines()):
    t,c,*g=map(int,line.split())
    mode=single['modes'][t];q=tuple(mode[2:8])
    i,j,b,u,x,y=cases[t]
    w=encode(tuple(g),q)
    assert tuple(r.bit_count()for r in w)==q and x<=c<=43-y
    high[u].append((n,c,F[j]%(1<<64),*w,*mode[8:]))
 order=sorted(high if keys is None else keys,key=lambda i:groups[i]['cost'])[begin:end]
 cards=json.loads((ROOT/'phase63/nextfaces/high-five.json').read_text())
 cards=[[w>>(i*16)&65535 for i in range(5)]for n,w,_ in cards if n==55]
 entries=[[len(B)],*B,[len(cards)],*cards]
 for u in order:
    row=groups[u];_,j,b,*_=row['members'][0]
    p=row['p'];pairs=row['pairs']
    lim=43-min(a[1]for a in high[u])
    lo=min(y for i,j,b,h,x,y in cases if h==u)
    assert lim<=row['lim']
    entries.append([u,len(pairs),row['q'][p],lim,lo,*chamber(F[j],p,b,0),*chamber(F[j],p,b,1),link(F[j],p,b)])
    entries.extend(pairs)
    entries.append([p,len(high[u]),*row['far']])
    entries.extend(high[u])
 return order,'\n'.join(' '.join(map(str,r))for r in entries).encode()
def src():
 return source().split(b'int main(){prepB();')[0]+(HERE/'column.inc').read_text().encode()
def run(k,d,begin,end):
 t=local.cpu();s=src();prep.old.compile(d,s)
 order,inp=info(k,d,begin,end)
 def limit():resource.setrlimit(resource.RLIMIT_CPU,(135,135)if '--record'in sys.argv else(1000,1000))
 res=sp.run([d/'scan'],input=inp,capture_output=True,preexec_fn=limit)
 rows=[list(map(int,r.split()))for r in res.stdout.splitlines()]
 if res.returncode==-9:
    end=begin+len(rows)
    order,inp=info(k,d,begin,end)
 else:assert not res.returncode,res.stderr[-1000:]
 assert [r[0]for r in rows]==order
 open_=res.stderr.decode().splitlines()[:sum(r[-1]for r in rows)]
 check=dict(src=hash(s),inp=hash(inp),rows=rows,open=open_)
 f=HERE/f'column{k}-{begin}-{end}.gz';elapsed=local.cpu()-t
 print(len(rows),list(map(sum,zip(*rows))),elapsed)
 if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=elapsed)).encode(),mtime=0))
 else:assert json.load(gzip.open(f))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(8 if '--eight'in sys.argv else 9,Path(d),int(sys.argv[1]),int(sys.argv[2]))
