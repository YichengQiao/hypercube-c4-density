"""Recreate input attribution and check status, membership and accounting."""
from sweep import *
def check_inputs():
 files=['phase84/spectrum/exact.json.gz','phase85/q5/tables.json.gz','phase87/q1/prices.json.gz']
 others={'phase80/facet':'single.cpp rectangle.cpp',
         'phase85/q5':'margin.py ledger.py local.py price.cpp joint.cpp adjacent.cpp local.cpp seal.inc alt.cpp neighbors.py',
         'phase86/q5':'pilot.py pass1.py',
         'phase86/links':'cached.py lazy.py links.py path.py visit.inc three.inc',
         'phase86/batch':'run.py locks.py focus.py'}
 files.extend(d+'/'+s for d,l in others.items()for s in l.split())
 return {f:digest((ROOT/f).read_bytes() if f.endswith('.gz')else(ROOT/f).read_text(encoding='utf8').encode())for f in files}
def count(d):
 p=start(d);m,b,cs,L,P,F=p
 s=plans(p)
 assert s==json.loads((HERE/'plans.json').read_text())
 assert sorted(i//2 for r in s.values()for i in r['ids'])==list(range(128))
 sig=json.loads((HERE/'sieve.json').read_text())['checked']
 stream=gzip.decompress((HERE/'survived.gz').read_bytes())
 assert sig['output']==digest(stream)and sig['indices']==digest(repr(m).encode())
 assert json.loads((HERE/'audit.json').read_text())['output']==digest(gzip.decompress((HERE/'coupled.gz').read_bytes()))
 assert len(P)==len(F)==len(stream.splitlines())==256
 for k,line in enumerate(stream.splitlines()):
    i,*ix=map(int,line.split());assert i==k and set(P[i])<=set(ix)
 reg={digest(x):x for x in (source(),fast.src())}
 gp=[];ct=Counter();allopen={}
 for code,plan in s.items():
    head,rows=prepare_input(p,plan['ids'])
    assert all(min(r[6:10])>0 and 43-sum(r[6:10])>=0 for r in rows.values())
    done={};T=0
    for f in sorted(HERE.glob('t%s-*.json.gz'%code)):
       z=json.load(gzip.open(f)); c=z['checked']
       y=check(z,head,rows,reg[c['source_sha256']])
       assert all(done.get(j,2)==2 for j in y)
       done.update(y)
       ct['workers']+=1;ct['peak_kib']=max(ct['peak_kib'],z['peak_kib'])
       T+=z['cpu'];ct['worker_cpu']+=z['cpu']
       for j,a,b,n,o in c['rows']:
           ct['tuples']+=a;ct['coherent']+=b;ct['steps']+=n;ct['largest']=max(ct['largest'],n)
    unclosed={j:done.get(j,3)for j in rows if done.get(j,3)}
    ct['ids']+=len(rows);ct['unknown']+=len(unclosed)
    ct['class_arrays']+=sum(r[0].bit_count()for r in rows.values())
    ct['classes_closed']+=sum(not(set(unclosed)&set(P[i]))for i in plan['ids'])
    gp.append([int(code),len(rows),len(unclosed),round(T,3)])
    if unclosed:allopen[code]=sorted(unclosed.items())
 ct['worker_cpu']=round(ct['worker_cpu'],3)
 return dict(inputs=check_inputs(),qualifying=len(m),pre=sum(sig['prior']),joint=sum(len(r.split())-1 for r in stream.splitlines()),coupled=sum(map(len,P)),groups=gp,totals=dict(ct),open=allopen)
if __name__=='__main__':
 if not __debug__:raise ValueError()
 t=cpu()
 with tempfile.TemporaryDirectory()as d:z=count(Path(d))
 print(z['totals'],cpu()-t)
 path=HERE/'summary.json'
 if '--record'in sys.argv:path.write_text(json.dumps(z,indent=1)+'\n')
 elif '--report'not in sys.argv:
    assert not z['open'] and z==json.loads(path.read_text())
