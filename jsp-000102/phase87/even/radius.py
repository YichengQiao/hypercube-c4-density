from far import *
def main(t,b):
    st=R.cores.cpu()
    R.sp.run(['g++','-march=native','-O3','-std=c++20',P/'distance.cpp','-o',t/'dist'],check=True)
    ref=json.loads((P/'far.json').read_bytes())['checked'];out={}
    for k,z in ref.items():
        f=t/('e'+k);assert R.cores.seal(f)==z['sha']
        with f.open('rb')as src:y=R.sp.run([t/'dist',str(b)],stdin=src,capture_output=True,check=True)
        hist=[list(map(int,r.split()))for r in y.stdout.splitlines()]
        stat=list(map(int,y.stderr.split()))
        assert stat[0]==sum(z['facets'].values())==sum(w for d,v,w in hist)
        ag=collections.Counter()
        for d,v,w in hist:ag[v]+=w
        print(k,stat,ag,max(d for d,v,w in hist),flush=True);out[k]=dict(hist=hist,stat=stat)
    f=P/'radius.json'
    obj=dict(cap=b,checked=out,cpu=R.cores.cpu()-st)
    if '--record'in sys.argv:f.write_text(json.dumps(obj,indent=1)+'\n')
    elif '--pilot'not in sys.argv:assert json.loads(f.read_bytes())['checked']==out
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    main(Path(sys.argv[1]).resolve(),int(sys.argv[2]))
