"""Generate physically mandatory joins from viable promoted prisms."""
from roots import *
def makecode():
    eq=D.parent/'equality'
    return (code().split('set<Q>valid;')[0]+(eq/'add.cpp').read_text().split('int main(')[0]+
            (eq/'joins.cpp').read_text().split('int main(')[0]+(D/'children.cpp').read_text())
def run(o):
    t=cpu();w=time.monotonic()
    ds,good=banks()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'a';compile(makecode(),exe)
        for mode in o.modes:
            t0=cpu()
            u,v=map(int,mode)
            bank=[ds[0][u],ds[1][v],sorted(good)]
            data=lines(bank)
            path=Path(o.parent+mode)
            lock=read(D/f'roots{mode}-0-{len(bank[1])}.json')['checked']
            assert sha(data)==lock['bank_sha']and stamp(path)==lock['stamp']
            out=Path(o.output+mode)
            with out.open('wb')as f:
                r=subprocess.run([exe,str(u),str(v),path,str(o.limit)],input=data,stdout=f,stderr=subprocess.PIPE,timeout=max(1,o.timeout-(cpu()-t)))
            if r.returncode:print(r.stderr[-5000:]);r.check_returncode()
            k,*rows=[list(map(int,l.split()))for l in r.stderr.splitlines()]
            assert k==[min(o.limit,lock['stamp'][0]//8)]
            totals=list(map(sum,zip(*rows)))[5:]
            assert sum(totals[:3])==sum(totals[3:])
            checked=dict(parents=k[0],rows=rows,totals=totals,stamp=stamp(out))
            info=dict(checked=checked,cpu_s=cpu()-t0,cumulative_cpu_s=cpu()-t,cumulative_wall_s=time.monotonic()-w,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
            dest=D/('children'+mode+(''if o.limit>=k[0]and k[0]*8==lock['stamp'][0]else str(o.limit))+'.json')
            if o.record:dest.write_text(json.dumps(info,indent=1)+'\n')
            if dest.exists():assert read(dest)['checked']==checked
            print(mode,k[0],totals[:3],sum(totals[:3]),checked['stamp'],info['cpu_s'],info['cumulative_cpu_s'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('parent')
    p.add_argument('output')
    p.add_argument('--limit',type=int,default=1000000000)
    p.add_argument('--timeout',type=int,default=100)
    p.add_argument('--modes',nargs='+',default=['00','10','01','11'])
    p.add_argument('--record',action='store_true')
    run(p.parse_args())
