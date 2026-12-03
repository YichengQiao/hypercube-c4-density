"""Build the two marked five-hole prism banks for the 5+8 split."""
from pathlib import Path
import subprocess as sp, itertools as it, json, sys, hashlib, gzip,resource,time
from collections import Counter
here=Path(__file__).resolve().parent; root=here.parents[1]
sys.path.insert(0,str(root/'phase74/marked128'))
import cores
def quota():
    return [s['q'] for s in json.loads((root/'phase82/forty/ledger.json').read_bytes())['spectra']]
def upper(t):
    return json.load(gzip.open(root/f'phase64/census/atlas{232-t+(t==102)}.json.gz'))['graphs']
def specs(t):
    v=upper(t);qs=set()
    for row in v:
        x=row[:6]
        for i,u in enumerate(x):
            if u.bit_count()==24+(t==102):qs.add(tuple(sorted(b.bit_count()for j,b in enumerate(x)if j!=i)))
    return sorted(qs)
def choices(t):
    v=set()
    for q in (quota()[:1]if t==102 else quota()):
        for p in specs(t):
            for r in set(it.permutations(p)):
                s=tuple(sorted(x-y for x,y in zip(q[1:],r)))
                if s[-1]<=21+(t==102) and sum(s[1:])<=82+2*(t==102):v.add(s)
    return sorted(v)
def source(t,export):
    s=cores.script()if export else cores.source()
    s=s.replace('if(is){cout','if(true){cout')
    if t==102:return s
    return s.replace('102',str(t)).replace('popcount(h)==6','popcount(h)==5').replace('k=63','k=31').replace('906192','201376')
def run(d,t,export=False):
    a=cores.cpu();w=time.monotonic();src=source(t,export)
    k=str(t)+('bank'if export else 'survey')
    sp.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',d/'run'],input=src.encode(),check=True)
    q=choices(t)
    with (d/k).open('wb')as f:
        rows=sp.run([d/'run'],input=''.join(' '.join(map(str,r))+'\n' for r in q).encode(),
                    check=True,stdout=f,stderr=sp.PIPE).stderr
    print(rows.decode())
    z=dict(checked=dict(source=hashlib.sha256(src.encode()).hexdigest(),sha=cores.seal(d/k),
       rows=[list(map(int,x.split())) for x in rows.splitlines()]),
       cpu_s=cores.cpu()-a,wall_s=time.monotonic()-w,peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    ref=here/(k+'.json')
    if '--record' in sys.argv:ref.write_text(json.dumps(z,indent=1)+'\n')
    else:assert z['checked']==json.loads(ref.read_text())['checked']
if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]),'--bank'in sys.argv)
