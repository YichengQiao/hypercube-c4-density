"""Read and check the complete 65-source distance-six ledger; --full regenerates it."""
from place import *
def physical(G):
 def e(x,i):return 1<<(64*i+(x%2**i)+(x>>(i+1)<<i))
 faces=[e(x,i)+e(x,j)+e(x^(1<<i),j)+e(x^(1<<j),i)
        for x in range(128)for i in range(7)for j in range(i)
        if not ((x>>i)|(x>>j))&1]
 assert len(set(faces))==672
 for base,labels in G.items():
    assert all((base&f).bit_count() in (1,3)for f in faces)
    for g in labels:
       assert (base^g).bit_count()==6 and all(g&f!=f for f in faces)
def go(d,record=False,full=False,pilot=False):
 t=cpu()
 G,F=setup()
 physical(G)
 if full:preis(d,F)
 p,ps=model(d)
 assert json.loads((T/'plans.json').read_text())==ps
 src=tight.source()
 sample={list(ps)[i]for i in (19,79,139)}if pilot else set()
 if full or pilot:old.compile(d,src)
 folder=T/'placements.gz';path=T/'summary.json'
 if record:
    catalog={f.name:json.load(gzip.open(f))for f in sorted(T.glob('t*-*.json.gz'))}
 else:catalog=json.load(gzip.open(folder))
 count=Counter()
 peak=total=0
 used=set()
 for code,r in ps.items():
    head,rows=engine.prepare_input(p,r['ids'])
    done={}
    for tag in sorted(n for n in catalog if n.startswith('t'+code+'-')):
       z=catalog[tag]
       assert tag not in used
       used.add(tag)
       checked=z['checked']
       sub=sweep.check(z,head,rows,src)
       assert all(done.get(j,2)==2 for j in sub)
       done.update(sub)
       if full or code in sample:
          out=old.measure(d,head,rows,z['ids'],checked['limit'],1200,code)
          out['checked']['source_sha256']=digest(src)
          assert out['checked']==checked
       for j,a,b,n,q in checked['rows']:
          count['closed']+=q==0
          count['capped']+=q==2
          count['steps']+=n
          count['max_steps']=max(count['max_steps'],n)
       total+=z['cpu']
       peak=max(peak,z['peak_kib'])
    assert set(done)==set(rows)and not any(done.values()),code
 assert set(catalog)==used
 x=json.load(gzip.open(T/'input.gz'))
 w=x['checked']
 assert digest(w['active'].encode())==w['stats']['output']
 assert digest(repr(p[0]).encode())==w['stats']['indices']
 assert sorted(i for v in ps.values()for i in v['ids'])==list(range(len(F)))
 res=dict(sources=len(G),labels=len(F),modes=len(p[0]),prior=sum(w['stats']['prior']),
        screened=sum(map(len,p[4])),plans=len(ps),batches=len(catalog),**count,
        worker_cpu=total,peak_kib=peak,pre_cpu=x['cpu'])
 print(res,flush=True)
 if record:
    assert not folder.exists()and not path.exists()
    folder.write_bytes(gzip.compress(json.dumps(catalog,separators=(',',':')).encode(),mtime=0))
    path.write_text(json.dumps(res,indent=2)+'\n')
 else:assert json.loads(path.read_text())==res
 print("audit CPU",cpu()-t,flush=True)
if __name__=='__main__':
 if not __debug__:raise ValueError
 p=argparse.ArgumentParser()
 a=p.add_mutually_exclusive_group()
 a.add_argument('--record',action='store_true')
 a.add_argument('--full',action='store_true')
 a.add_argument('--pilot',action='store_true')
 o=p.parse_args()
 with tempfile.TemporaryDirectory()as tmp:go(Path(tmp),o.record,o.full,o.pilot)
