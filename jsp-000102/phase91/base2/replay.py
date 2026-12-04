"""Check the labelled 303-source results. Only complete sources contribute."""
from sweep2 import *
import wide
def go(d,a):
 t=cpu()
 pre=physical(d),physical_alt(d)
 def occupied(g,x,i):return (g>>(64*i+x%2**i+(x>>(i+1)<<i)))&1
 for g,b in zip(pre[0][-1],pre[1][-1],strict=True):
    testq=[0]*7
    for x in range(128):
       y=(x&~6)+((x&2)<<1)+((x&4)>>1)
       for i,m in enumerate((0,2,1,3,4,5,6)):
          assert occupied(g,x,i)==occupied(b,y,m)
          if (x>>i)&1:continue
          testq[i]+=occupied(g,x,i)
          for j in range(i):
             if (x>>j)&1:continue
             assert occupied(g,x,i)^occupied(g,x,j)^occupied(g,x^2**j,i)^occupied(g,x^2**i,j)
    assert testq==[47,45,45,43,43,41,39]
 files=[json.load(gzip.open(P/f))for f in ['bases.gz','other.gz']]
 if a.full:
    assert files[0]==screen(d,2,0,60)
    assert files[1]==switched(d)
 for p,f in zip(pre,files):
    assert digest(f['active'].encode())==f['stats']['output']
    assert digest(repr(p[0]).encode())==f['stats']['indices']
 raw=json.loads((P/'reading.json').read_text())
 assert sorted(x[1]for x in raw)==list(range(60))
 read={x[1]:x[0]for x in raw}
 assert read[3]==0
 sources={digest(raw):raw for raw in [model.source(),wide.source()]}
 archive=P/'records.gz';summary=P/'summary.json'
 if a.record:
    files=sorted(P.glob('t*-*.json.gz'))
    cat={v.name:json.load(gzip.open(v))for v in files}
    for b in (1,2):cat[f't3{b}-0000.json.gz']=json.load(gzip.open(P/f'b3x{b}.gz'))
 else:cat=json.load(gzip.open(archive))
 active=None
 solved=[];use=set()
 peak=steps=capped=closed=maximum=0;elapsed=0.
 census=dict()
 for i in range(60):
    if i in [0,4]:continue
    tags=sorted(n for n in cat if n.startswith((f't{i}1-',f't{i}2-')))
    if not tags:continue
    h,r=engine.prepare_input(pre[read[i]],[i])
    done={};cost=0.
    for f in tags:
       z=cat[f]
       cs=z['checked']['source_sha256']
       v=sweep.check(z,h,r,sources[cs])
       assert all(done.get(j,2)==2 for j in v)
       done.update(v)
       if a.full or (a.pilot and i==28):
          wd=d/cs
          if not wd.exists():wd.mkdir();old.compile(wd,sources[cs])
          y=old.measure(wd,h,r,z['ids'],z['checked']['limit'],1800,i)
          y['checked']['source_sha256']=cs
          assert y['checked']==z['checked']
       cost+=z['cpu']
    if set(done)!=set(r)or any(done.values()):
       assert a.record
       print('omitted incomplete',i,len(done),len(r),Counter(done.values()))
       continue
    use.update(tags)
    for f in tags:
       z=cat[f]
       peak=max(peak,z['peak_kib'])
       for j,l,b,n,status in z['checked']['rows']:
          steps+=n;maximum=max(n,maximum)
          capped+=status==2
          closed+=status==0
    solved.append(i);elapsed+=cost
    census[str(i)]=[read[i],len(r),cost]
 restored=json.loads((T/'summary.json').read_text())
 assert [q['index']for q in restored]==[0,4]
 assert all(q['base']==hex(pre[0][-1][q['index']])for q in restored)
 missing=sorted(set(range(60))-set(solved)-{0,4})
 assert (a.record or set(cat)==use)and not set(solved)&{0,4}
 out=dict(solved_here=solved,restored_earlier=[0,4],missing=missing,children=741*len(solved),
       closed=closed,capped=capped,steps=steps,maximum=maximum,peak=peak,workers_cpu=elapsed,by_source=census)
 if a.record:
    assert not summary.exists()and not archive.exists()
    summary.write_text(json.dumps(out,indent=1)+'\n')
    archive.write_bytes(gzip.compress(json.dumps({k:cat[k]for k in sorted(use)},separators=(',',':')).encode(),mtime=0))
 else:assert json.loads(summary.read_text())==out
 out.pop('by_source')
 print(out)
 print('audit CPU',cpu()-t)
if __name__=='__main__':
 if not __debug__:raise ValueError
 p=argparse.ArgumentParser()
 q=p.add_mutually_exclusive_group()
 for k in ['record','pilot','full']:q.add_argument('--'+k,action='store_true')
 with tempfile.TemporaryDirectory()as tmp:go(Path(tmp),p.parse_args())
