"""Opposite-sheet pilot independent of the near prism census."""
from cross import *
import five
def build(d):
    s=five.roots.code().split("int main(")[0]
    s+=(root/'phase74/both/children.cpp').read_text().split("int perm(")[0]
    s+=(here/'reverse.cpp').read_text()
    sp.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',d/'reverse'],input=s.encode(),check=True)
def run(d,k):
    s=cores.cpu();w=time.monotonic()
    bank=[r[:6]for r in data(99)]
    info=label(k);q=info['q'];arm=info['far'];z=[]
    seen=set()
    for u,v,a,b in sorted(arm):
        key=min(tuple(sorted(zip(u,v))),tuple(sorted(zip(v,u))))
        if key in seen:continue
        seen.add(key)
        if a>b:u,v,a,b=v,u,b,a
        z.append([len(z),*u,*v,a,b])
    units=[[len(bank)],*bank,*z]
    inp=''.join(' '.join(map(str,x))+'\n' for x in units).encode()
    path=d/f'f{k}'
    with path.open('wb')as f:
        y=sp.run([d/'reverse','out'],input=inp,stdout=f,stderr=sp.PIPE,check=True)
    stats=[list(map(int,row.split()))for row in y.stderr.splitlines()]
    assert len(stats)==len(z)
    assert path.stat().st_size==48*sum(sum(r[4:])for r in stats)
    r=dict(checked=dict(arms=z,stat=stats,sha=cores.seal(path)),cpu_s=cores.cpu()-s,wall_s=time.monotonic()-w)
    print(k,[sum(t)for t in zip(*[x[3:]for x in stats])][:12],r['cpu_s'])
    ref=here/f'reverse{k}.json'
    if '--record'in sys.argv:ref.write_text(json.dumps(r,indent=2)+'\n')
    else:assert r['checked']==json.loads(ref.read_text())['checked']
if __name__=='__main__':
    d=Path(sys.argv[1]);build(d)
    for k in [1,3,4,5,6,8,9]:run(d,k)
