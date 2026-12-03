from audit import *
from trit_count import components
def run():
    t=cpu();inputs=survivors();lines=[]
    q=read(D/'odd.json.gz')['checked']['rows']
    for h,score,a,b,_,_ in q:
        if score!=56:continue
        k=len(components(h));n=a*b//2**k
        targets=[v for v in inputs[h]if all(z%2 for z in v)]
        r=[h,k,n,len(targets),*itertools.chain.from_iterable(targets)]
        lines.append(' '.join(map(str,r)))
    with tempfile.TemporaryDirectory()as td:
        w=Path(td)/'run'
        subprocess.run(['g++','-std=c++20','-march=native','-O3',D/'atlas.cpp','-o',w],check=True)
        v=subprocess.run([w],capture_output=True,text=True,input='\n'.join(lines),check=True)
    rows=[list(map(int,r.split()))for r in v.stdout.splitlines()]
    hist=[list(map(int,r.split()))for r in v.stderr.splitlines()]
    assert len(rows)==2354 and sum(len(r)-2 for r in rows)==89465 and sum(b for a,b in hist)==2120320
    print('profiles',sum(r[1]for r in rows),'hist',hist,cpu()-t)
    result=dict(histogram=hist,rows=rows)
    f=D/'atlas.json.gz'
    if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=result,cpu_s=cpu()-t),separators=(',',':')).encode(),mtime=0))
    else:assert read(f)['checked']==result
if __name__=='__main__':run()
