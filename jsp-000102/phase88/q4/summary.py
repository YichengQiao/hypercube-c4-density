"""Rebuild the input of every worker; check hashes, membership and coverage."""
from search import *
import tight
def check_inputs():
 f=['phase84/spectrum/exact.json.gz','phase85/q5/tables.json.gz']
 others={'phase80/facet':'single.cpp rectangle.cpp',
         'phase85/q5':'margin.py ledger.py local.py price.cpp joint.cpp adjacent.cpp local.cpp seal.inc alt.cpp neighbors.py',
         'phase86/q5':'pilot.py pass1.py',
         'phase86/links':'cached.py lazy.py links.py path.py visit.inc three.inc',
         'phase86/batch':'run.py locks.py focus.py',
         'phase87/q3':'fast.inc',
         'phase87/q1':'prep.py sieve.py cross.py engine.py fast.py sweep.py',
         'phase88/q4':'base.py search.py tight.py run4.py control.py atlas.py vector.py summary.py prices.json.gz'}
 f.extend(d+'/'+s for d,l in others.items()for s in l.split())
 return {s:digest((ROOT/s).read_bytes() if s.endswith('.gz')else(ROOT/s).read_text(encoding='utf8').encode())for s in f}
def check(d):
 p=getp(d);m,b,cs,L,P,F=p
 s=plans(p)
 assert s==json.loads((HERE4/'plans.json').read_text())
 assert sorted(i for r in s.values()for i in r['ids'])==list(range(184))
 sig=json.loads((HERE4/'sieve.json').read_text())['checked']
 stream=gzip.decompress((HERE4/'survived.gz').read_bytes())
 assert sig['output']==digest(stream)and sig['indices']==digest(repr(m).encode())
 assert len(P)==len(F)==len(stream.splitlines())==184
 for k,line in enumerate(stream.splitlines()):
    i,*ix=map(int,line.split())
    assert i==k and list(P[i])==ix
 seen=set();gp=[];ct=Counter();allopen={}
 for code,plan in s.items():
    head,rows=engine.prepare_input(p,plan['ids'])
    assert all(min(r[6:10])>0 and 43-sum(r[6:10])>=0 for r in rows.values())
    done={};T=0;src=tight.worker(int(code))
    for f in sorted(HERE4.glob('t%s-*.json.gz'%code)):
       seen.add(f)
       z=json.load(gzip.open(f)); c=z['checked']
       y=sweep.check(z,head,rows,src)
       assert all(done.get(j,2)==2 for j in y)
       done.update(y)
       ct['workers']+=1;ct['peak_kib']=max(ct['peak_kib'],z['peak_kib'])
       T+=z['cpu'];ct['worker_cpu']+=z['cpu']
       for j,a,b1,n,o in c['rows']:
           ct['tuples']+=a;ct['coherent']+=b1;ct['steps']+=n;ct['largest']=max(ct['largest'],n)
    unclosed={j:done.get(j,3)for j in rows if done.get(j,3)}
    ct['ids']+=len(rows);ct['unknown']+=len(unclosed)
    ct['class_arrays']+=sum(r[0].bit_count()for r in rows.values())
    ct['classes_closed']+=sum(not(set(unclosed)&set(P[i]))for i in plan['ids'])
    gp.append([int(code),len(rows),len(unclosed),round(T,3)])
    if unclosed:allopen[code]=sorted(unclosed.items())
 assert set(HERE4.glob('t*-*.json.gz'))==seen
 assert ct['class_arrays']==sum(map(len,P))
 ct['worker_cpu']=round(ct['worker_cpu'],3)
 records=digest(''.join(f.name+' '+digest(f.read_bytes())+'\n'for f in sorted(seen)).encode())
 return dict(inputs=check_inputs(),workers_digest=records,qualifying=len(m),pre=sum(sig['prior']),joint=sum(map(len,P)),groups=gp,totals=dict(ct),open=allopen)
if __name__=='__main__':
 if not __debug__:raise ValueError()
 t=cpu()
 with tempfile.TemporaryDirectory()as d:z=check(Path(d))
 print(z['totals'],cpu()-t)
 path=HERE4/'summary.json'
 if '--report'not in sys.argv:
    assert not z['open']
    if '--record'in sys.argv:path.write_text(json.dumps(z,indent=1)+'\n')
    else:assert z==json.loads(path.read_text())
