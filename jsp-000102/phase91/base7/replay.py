"""Verify complete and partial pilot records. --full repeats every selected batch."""
from solve import *
def go(d,full):
 t=cpu()
 obj=json.load(gzip.open(f))
 x=obj['checked']
 if full:assert screen(d,7,0,32)==x
 src=source()
 if full:old.compile(d,src)
 p=setup(d)
 assert digest(x['active'].encode())==x['stats']['output'] and digest(repr(p[0]).encode())==x['stats']['indices']
 counts=[len(line.split())-1 for line in x['active'].splitlines()]
 labels=list(range(32));log={};closed=[];pending={}
 for i in labels:
    paths=sorted(P.glob(f't{i}-*.json.gz'))
    if not paths:continue
    head,rows=engine.prepare_input(p,[i]);result={}
    ns=spent=peak=cap=0
    for path in paths:
       z=json.load(gzip.open(path))
       q=sweep.check(z,head,rows,src)
       assert all(result.get(j,2)==2 for j in q)
       if full:
          trial=old.measure(d,head,rows,z['ids'],z['checked']['limit'],1200,i)
          trial['checked']['source_sha256']=digest(src)
          assert trial['checked']==z['checked']
       result.update(q)
       ns+=sum(r[-2]for r in z['checked']['rows'])
       spent+=z['cpu'];peak=max(peak,z['peak_kib']);cap+=sum(v==2 for v in q.values())
    unresolved=[j for j in rows if result.get(j,3)]
    if not unresolved:closed.append(i)
    else:pending[str(i)]=len(unresolved)
    log[str(i)]=dict(word=hex(p[-1][i]),arrays=len(rows),excluded=len(rows)-len(unresolved),
                     batches=len(paths),caps=cap,steps=ns,cpu=spent,peak_kib=peak)
 out=dict(pre_cpu=obj['cpu'],phases=[sum(x['stats']['prior']),sum(counts),sum(map(len,p[4]))],
     bases=log,closed=closed,excluded_labels=741*len(closed),pending=pending,
     uncredited=[i for i in labels if str(i)not in log])
 print(out,'cpu',cpu()-t)
 path=P/'summary.json'
 if '--record'in sys.argv:path.write_text(json.dumps(out,indent=2)+'\n')
 else:assert json.loads(path.read_text())==out
if __name__=='__main__':
 if not __debug__:raise ValueError
 with tempfile.TemporaryDirectory()as tmp:go(Path(tmp),'--full'in sys.argv)
