"""Check all sealed shards and update the upper cover without invoking C++."""
from run import *
import focus
from functools import lru_cache
from locks import check_sources
def allgroups(d):
 check_sources()
 # The local prices and modes do not depend on the grouping of labels.
 old.ledger.calc=lru_cache(maxsize=1)(old.ledger.calc)
 registry={digest(g()) for g in (focus.original,focus.source)}
 codes=sorted({int(f.stem[1:].split('-')[0])for f in HERE.glob('b*-*.json.gz')})
 ex={21,22,35,36,27,28,41,42,49,50,67,68,4,5,15,16,51,52,69,70}
 S={i:set(map(int,r.split()[1:]))for i,r in enumerate(gzip.open(old.D/'remaining.txt.gz'))if i not in ex}
 out={}
 for code in codes:
    ids,head,rows,groups=load(code,d)
    assert all(min(r[6:10])>0 for r in rows.values())
    ledger={}; workers=0;peak=steps=tuples=retries=0;most=0;shards=0
    for f in sorted(HERE.glob('b%d-*.json.gz'%code)):
       z=json.load(gzip.open(f));sh=z['checked']['source_sha256']
       assert sh in registry
       state=check(z,head,rows,sh);shards+=1
       assert all(ledger.get(j,2)==2 for j in state)
       ledger.update(state)
       workers+=z['cpu'];peak=max(peak,z['peak_kib'])
       for j,a,b,c,y in z['checked']['rows']:
           steps+=c;tuples+=a;retries+=b;most=max(most,c)
    missing=[[j,rows[j][0],ledger.get(j,3)]for j in rows if ledger.get(j,3)]
    for i in ids:
       S[i].difference_update(j for j,y in ledger.items()if y==0)
       if not S[i]:del S[i]
    out[str(code)]=dict(ids=list(ids),arrays=len(rows),shards=shards,open=missing,steps=steps,largest=most,tuples=tuples,retries=retries,worker_cpu=round(workers,3),peak_kib=peak)
 F=old.neighbors.graph()
 result=dict(batches=out,ordinary=len({F[i]%(2**384)for i in S}),far=len(S),
             pairs=sum(map(len,S.values())),distinct=len(set().union(*S.values())))
 print({**result,'batches':[{**r,'open':len(r['open'])}for r in out.values()]})
 return result
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:result=allgroups(Path(d))
 path=HERE/'summary.json'
 if '--record'in sys.argv:path.write_text(json.dumps(result,indent=1)+'\n')
 else:assert json.loads(path.read_text())==result
