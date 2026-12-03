"""All promotable size-128 lower prisms via their size-129 parents."""
from pathlib import Path
import sys
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'both'))
from children import *
def input_data(start,stop):
    low,_,_=inputs()
    ds,good=banks()
    return lines([low[start:stop],ds[1][1],sorted(good)])
def main(o):
    t=cpu();wall=time.monotonic()
    data=input_data(o.start,o.stop)
    assert 0<=o.start<o.stop<=65729 and o.stop-o.start<=65536
    prefix=f'{o.start}-{o.stop}'
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run'
        if o.action=='parents':
            s=code()
            args=['0','4']
        else:
            s=makecode().replace('assert(candidates(g).empty());','if(s==25)assert(candidates(g).empty());')
            assert stamp(o.src)==read(P/f'parents{prefix}.json')['checked']['stamp']
            args=[str(o.src),'1000000000']
        compile(s,exe)
        with o.out.open('wb')as f:
            r=subprocess.run([exe,'1','0',*args],input=data,stdout=f,stderr=subprocess.PIPE,timeout=o.timeout)
        if r.returncode:print(r.stderr[-2000:]);r.check_returncode()
    if o.action=='parents':
        rows=[list(map(int,v.split()[:-1]))for v in r.stderr.splitlines()]
        assert [r[0]for r in rows]==list(range(4))
        sums=list(map(sum,zip(*rows)))[1:]
        assert o.out.stat().st_size==8*sum(sums[:-1])
    else:
        k,*rows=[list(map(int,v.split()))for v in r.stderr.splitlines()]
        assert o.src.stat().st_size==8*k[0]
        sums=list(map(sum,zip(*rows)))[5:]
        assert sum(sums[:3])==sum(sums[3:])
    ck=dict(bank=sha(data),rows=rows,totals=sums,stamp=stamp(o.out))
    info=dict(checked=ck,cpu_s=cpu()-t,wall_s=time.monotonic()-wall,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    file=P/(o.action+prefix+'.json')
    if o.record:file.write_text(json.dumps(info,indent=1)+'\n')
    if file.exists():assert read(file)['checked']==ck
    print(sums,ck['stamp'],info['cpu_s'],info['peak_kib'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('action',choices=['parents','cores'])
    p.add_argument('start',type=int);p.add_argument('stop',type=int)
    p.add_argument('out',type=Path)
    p.add_argument('--src',type=Path)
    p.add_argument('--timeout',type=int,default=120)
    p.add_argument('--record',action='store_true')
    main(p.parse_args())
