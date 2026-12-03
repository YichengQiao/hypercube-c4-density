"""Verify every joint decision. --full regenerates the scalar inputs."""
from local import *
from tempfile import TemporaryDirectory
import local,profile_build,adjacent,joint,price,ledger,links
files='prof c0 c1 c2 l0 l1 a2 a3 p0 p1 p2'.split()
def digest(b):return hashlib.sha256(b).hexdigest()
def run(d,record=False,full=False):
 t=cpu();w=time.monotonic()
 if record:
    obj={p:(d/p).read_text()for p in files}
    (D/'tables.json.gz').write_bytes(gzip.compress(json.dumps(obj).encode(),mtime=0))
 elif not full:
    obj=json.load(gzip.open(D/'tables.json.gz'))
    for p in files:(d/p).write_text(obj[p])
 else:
    profile_build.build_profiles(d)
    for tool in ['local','links','adjacent','price']:local.build(d,tool)
    for j in range(3):local.scan(d,j,j<2)
    for j in range(2):links.run(d,j)
    for j in (2,3):adjacent.run(d,j)
    for j in range(3):price.run(d,j)
    obj=json.load(gzip.open(D/'tables.json.gz'))
    for p in files:assert obj[p]==(d/p).read_text()
 if not record:
    joint.compile(d)
    joint.feed(d,range(77))
    with open(d/'trial','rb')as f,open(d/'final','wb')as o,open(d/'track','wb')as e:
        sp.run([d/'joint'],stdin=f,stdout=o,stderr=e,check=True)
 modes,_,initial=ledger.calc(d)
 raw=(d/'final').read_bytes()
 if record:(D/'remaining.txt.gz').write_bytes(gzip.compress(raw,mtime=0))
 assert gzip.decompress((D/'remaining.txt.gz').read_bytes())==raw
 track=[list(map(int,s.split()))for s in open(d/'track')if s[0].isdigit()]
 assert len(track)==len(raw.splitlines())==77
 cases=[];seen=set()
 for k,(b,ctr)in enumerate(zip(raw.splitlines(),track)):
    i,*ix=map(int,b.split())
    assert i==k==ctr[0] and ix==sorted(set(ix)) and set(ix)<=set(initial[i])
    assert sum(max(modes[j][5])==1 for j in ix)==ctr[1]
    assert len(ix)==ctr[1]+ctr[2]
    cases.append([k,len(initial[i]),*ctr[1:],len({modes[j][4]for j in ix})])
    seen.update(ix)
 chk=dict(hashes={x:digest((d/x).read_bytes())for x in files+['trial','final']},
     mode_count=len(modes),mode_sha=digest(json.dumps(modes).encode()),
     distinct_remaining=len(seen),cases=cases,totals=[sum(v)for v in zip(*cases)][1:-1])
 print(chk['totals'],len(seen))
 out=dict(checked=chk,cpu_s=cpu()-t,wall_s=time.monotonic()-w,
      peak_kib=max(resource.getrusage(x).ru_maxrss for x in [resource.RUSAGE_CHILDREN,resource.RUSAGE_SELF]))
 ref=D/'receipt.json'
 if record:ref.write_text(json.dumps(out,indent=1)+'\n')
 else:assert json.loads(ref.read_bytes())['checked']==chk
 print({x:v for x,v in out.items()if x!='checked'})
if __name__=='__main__':
 if not __debug__:raise ValueError
 if '--record'in sys.argv:run(Path(sys.argv[1]),True)
 else:
    with TemporaryDirectory()as td:run(Path(td),full='--full'in sys.argv)
