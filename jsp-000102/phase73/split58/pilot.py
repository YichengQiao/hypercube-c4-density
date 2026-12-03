"""Exact compatible placement counts, and matching trials on a stratified sample."""
from color import *
def main():
    start=cpu();deck=json.loads(gzip.decompress((D/'cards.json.gz').read_bytes()))['checked']
    base=[t for t in json.loads((D.parent/'near246/screen.json').read_bytes())['checked']['remaining']if t[0]==37]
    inp=[str(len(base))]+[' '.join(map(str,t))for t in base]
    spec=lambda r:''.join(str(v)for v in sorted(k.bit_count()for k in r[:5]))
    ctr=Counter(spec(r)for r in deck);ix=Counter()
    for i,r in enumerate(deck):
        key=spec(r)
        test=ix[key]in {(2*m+1)*ctr[key]//40 for m in range(20)}
        ix[key]+=1
        inp.append(' '.join(map(str,[i,int(test)]+r[:6])))
    with tempfile.TemporaryDirectory()as td:
        p=Path(td)
        (p/'db').write_bytes(subprocess.check_output([sys.executable,'-B',J/'phase72/bulk/sample.py','bank']))
        subprocess.run(['g++','-std=c++20','-march=native','-O3',D/'pilot.cpp','-o',p/'trial'],check=True)
        rows=subprocess.check_output([p/'trial',p/'db'],input=('\n'.join(inp)+'\n').encode(),timeout=28)
    out=[list(map(int,r.split()))for r in rows.splitlines()]
    assert [s[0]for s in out]==list(range(len(deck)))
    summary={}
    for k in sorted(ctr):
        sub=[r for r in out if spec(deck[r[0]])==k];sample=[r for r in sub if r[2]>=0]
        z=set(u[1]for u in sub);assert len(z)==1 and len(sample)==20
        summary[k]=dict(low=len(sub),per_low=next(iter(z)),size=sum(r[1]for r in sub),matches=sum(r[2]for r in sample),
            better=sum(r[3]for r in sample),sample=sample)
        print(k,{k:v for k,v in summary[k].items()if k!='sample'})
    dest=D/'pilot.json'
    if '--record'in sys.argv:dest.write_text(json.dumps(dict(checked=summary,cpu_s=cpu()-start))+'\n')
    else:assert json.loads(dest.read_text())['checked']==summary
    print(cpu()-start)
if __name__=='__main__':main()
