"""Complete physical near-prism compatibility without hole or quota prescreens."""
from sample import *
def seeds():
    lo=[r+[v] for r,v in zip(read(J/'phase73/min37/prisms.json.gz')['low'],read(D/'volume.json.gz'),strict=True)]
    hi=[r[:7]for r in read(J/'phase64/census/atlas131.json.gz')['graphs']if 25 in spec(r)]
    lines=[]
    for s in (lo,hi):lines+=[str(len(s))]+[' '.join(map(str,r))for r in s]
    return ('\n'.join(lines)+'\n').encode()
def source():
    return SOURCE[:SOURCE.index('using Bank=')]+SOURCE[SOURCE.index('int rank27('):SOURCE.index('struct Job')]+(D/'pairs.cpp').read_text()
def compile(s,exe):
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',exe],input=s.encode(),check=True)
def run(o):
    start=cpu();wall=time.monotonic()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'a';compile(source(),exe)
        dat=seeds();t=cpu()
        r=subprocess.run([exe,str(o.begin),str(o.end)],input=dat,capture_output=True,timeout=o.timeout,check=True)
    counts,*rows=[list(map(int,s.split()))for s in r.stderr.splitlines()]
    assert all(tuple(z[:5]) in targets()for z in rows)
    assert len(r.stdout)==counts[-1]*8
    if o.out:o.out.write_bytes(r.stdout)
    checked=dict(seed_sha=sha(dat),counts=counts,by_quota=rows,stream_sha=sha(r.stdout))
    info=dict(checked=checked,match_s=cpu()-t,cpu_s=cpu()-start,wall_s=time.monotonic()-wall,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=D/f'pairs{o.begin}-{o.end}.json'
    if o.record:f.write_text(json.dumps(info,indent=1)+'\n')
    if f.exists():assert read(f)['checked']==checked
    print(info)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name,v in [('begin',0),('end',421),('timeout',165)]:p.add_argument('--'+name,type=int,default=v)
    p.add_argument('--out',type=Path);p.add_argument('--record',action='store_true')
    run(p.parse_args())
