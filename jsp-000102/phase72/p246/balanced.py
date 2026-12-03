"""Disaggregate quotas on the two hole masks allowing >246."""
from trits import *
def main(o):
    start=cpu();g=groups(False);out=[]
    file=D/(o.name+'.json.gz')
    if not o.record:ref=read(file.name)
    skip=set()
    for prior in o.prior:
        skip.update(tuple(s['id'])for s in read(prior+'.json.gz')if s['complete'])
    ids=[(i,d)for i in [3110,3517]for d in range(len(g[i][1]))if (i,d)not in skip]if o.record else [s['id']for s in ref]
    with tempfile.TemporaryDirectory()as d:
        p=Path(d);checker(p)
        for i,k in ids:
            if o.record and cpu()-start>o.budget:break
            h,q=g[i];r=single(p,[i,k],h,[q[k]],o,None if o.record else ref[len(out)])
            out.append(r)
            print(i,k,r['complete'],Counter(int(w,16).bit_count()for w in r['words']),round(cpu()-start,2),flush=True)
    if o.record:file.write_bytes(gzip.compress(json.dumps(dict(checked=out,cpu_s=cpu()-start),separators=(',',':')).encode(),mtime=0))
    else:assert out==ref
    print(len(out),sum(v['complete']for v in out),cpu()-start)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('name');p.add_argument('--record',action='store_true')
    p.add_argument('--prior',nargs='*',default=[])
    p.add_argument('--conf',type=int,default=25000);p.add_argument('--budget',type=float,default=50)
    p.add_argument('--per',type=float,default=0.5);p.add_argument('--limit',type=int,default=3000)
    main(p.parse_args())
