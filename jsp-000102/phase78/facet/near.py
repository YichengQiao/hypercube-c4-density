"""Direct near-pair placement and join calculation on selected quota rows."""
import sys, json, time, gzip, struct, itertools, resource, subprocess
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
P=J/'phase77/facet'
sys.path.insert(0,str(P))
from forty import load, script, compile, marked, split, lines, graph, sha, code75, cpu
def targets(q):
    s={tuple(sorted(a-b for a,b in zip(q,u)))for u in set(itertools.permutations((21,21,21,21,23)))}
    return sorted(r for r in s if min(r)>=18 and max(r)<=22)
def planned(ix):
    q=json.loads((P/'ledger.json').read_text())['pending'][ix]
    return next(r for r in json.loads((P/'plan.json').read_text())if r['q']==q)
def save_file(name,checked,t,w):
    name=D/(name+'.json')
    r=dict(checked=checked,cpu=cpu()-t,wall=time.monotonic()-w,
           peak_kib=max(resource.getrusage(k).ru_maxrss for k in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    if '--record'in sys.argv:name.write_text(json.dumps(r,indent=1)+'\n')
    assert json.loads(name.read_text())['checked']==checked
def run(d,ix):
    t=cpu();w=time.monotonic()
    refs=planned(ix); q=tuple(refs['q'])
    d.mkdir(parents=True,exist_ok=True)
    exe=d/'gen';src=script()
    assert src.count('if(is){cout.write')==1
    compile(src.replace('if(is){cout.write','{cout.write'),exe)
    low=targets(q)
    z=subprocess.run([exe],input=''.join(' '.join(map(str,r))+'\n' for r in low).encode(),
        capture_output=True,check=True,timeout=90)
    l128=[g[:6]for g in struct.iter_unpack('<7I',z.stdout)]
    census=[list(map(int,r.split()))for r in z.stderr.splitlines()]
    assert [tuple(r[:5])for r in census]==low and len(l128)==sum(r[5]+r[7]for r in census)
    print(census,flush=True)
    u132=[g for g in graph(132)if any(x.bit_count()==25 for x in g[:6])]
    l129=[g[:6]for g in struct.iter_unpack('<8I',gzip.decompress((J/'phase74/near129/atlas.gz').read_bytes()))]
    u131=[g for g in graph(131)if any(x.bit_count()==25 for x in g[:6])]
    h,l,_=load()
    # Only relabel compatible 25-column graphs. The second class is placed in all orientations.
    spectra={tuple(sorted(v.bit_count()for v in r[:6])[:-1])for r in l}
    keep={tuple(sorted(a-b for a,b in zip(q,u)))for p in spectra for u in itertools.permutations(p)}
    hi=[marked(r,25)for r in h if tuple(sorted(v.bit_count()for v in r[:6])[:-1])in keep]
    exe=d/'near'
    compile(code75().split('int main(')[0]+(J/'phase75/near/k45.cpp').read_text(),exe)
    info=[]
    for k,x,y in [(6,l128,u132),(6,l129,u131),(7,hi,l)]:
        num=10*ix+len(info)
        x,y=split(x,y,{q})
        dest=d/(str(num)+'.out')
        with dest.open('wb')as f:
            z=subprocess.run([exe,str(k)],stdout=f,stderr=subprocess.PIPE,
                input=lines([x,y,[q]]),check=True,timeout=120)
        counts=list(map(int,z.stderr.split()))
        info.append(dict(tag=num,lo=len(x),hi=len(y),counts=counts,sha=sha(dest)))
        print(info[-1],flush=True)
    expected=6144*sum(row[5]+row[7]for row in census for a in range(5)
                if tuple(sorted(n+21+2*(a==b)for b,n in enumerate(row[:5])))==q)
    assert [v['counts'][1]for v in info]==[expected,refs['mid'],refs['high']]
    save_file('near'+str(ix),dict(q=list(q),low=census,streams=info),t,w)
if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]))
