"""A non-greedy placement control on the first class in every low spectrum."""
from join import *
def run():
    t=cpu()
    rows=struct.iter_unpack('<8I',gzip.decompress((D/'atlas.gz').read_bytes()))
    roots={}
    for q in rows:
        key=(tuple(sorted(w.bit_count()for w in q[:6])),q[6]!=46080)
        roots.setdefault(key,q[:7])
    high=json.load(gzip.open(F/'prisms.json.gz'))['high']
    req=sorted({v[1:]for v,r in catalogue()if v[0]==37})
    b=[]
    for r in list(roots.values()),high,req:
        b.append(str(len(r)));b.extend(' '.join(map(str,v))for v in r)
    data='\n'.join(b).encode()
    code=material().replace('if(!impossible(u,b))','if(getenv("DIRECT")||!impossible(u,b))')
    with tempfile.TemporaryDirectory()as p:
        exe=Path(p)/'cover'
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',exe],input=code.encode(),check=True)
        a,b=[subprocess.run([exe],env=env,input=data,capture_output=True,check=True)for env in ({},{'DIRECT':'1'})]
    x,y=[list(map(int,p.stderr.split()))for p in (a,b)]
    assert a.stdout==b.stdout and 0<x[5]<x[3]==y[5]==y[3] and x[6:]==y[6:] and x[8]>0
    ck=dict(inputs=len(roots),early=x,direct=y,sha=digest(a.stdout))
    f=D/'test.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=ck,cpu_s=round(cpu()-t,3)),indent=2)+'\n')
    assert json.loads(f.read_text())['checked']==ck
    print(ck,cpu()-t)
if __name__=='__main__':run()
