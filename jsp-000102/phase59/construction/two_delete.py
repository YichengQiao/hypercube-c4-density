"""Complete the two-horizontal-deletion search on the same aligned facet pairs."""
from unrestricted import *
def run(record):
    layers=[[inputs(s,i)[0] for i in range(n)] for s,n in enumerate((46,87))]
    R=inputs(0,0)[2]; data=[];best=None
    for i,L in enumerate(layers[0]):
      for j,U in enumerate(layers[1]):
        if i==j==0:continue
        G=L&U; M=matching(G)
        if len(M)>45:continue
        possible=set()
        for e in M:
            M1=matching(G-{e})
            if len(M1)>44:continue
            assert len(M1)>=44
            for f in M1:
                dd=tuple(sorted((e,f)))
                if dd in possible:continue
                if len(matching(G-{e,f}))<=43:possible.add(dd)
        data.append(dict(i=i,j=j,matching=len(M),pairs=[list(map(list,p)) for p in sorted(possible)]))
        for dd in sorted(possible):
            C=shore(G-set(dd),R)
            assert len(C)==85
            fixed,free,side=(L,U,0) if i else (U,L,1)
            actual=graph(fixed,free-set(dd),C,side)
            assert len(actual)==681 and verify_graph(actual)[4]==0
            score=(len(C&R),-i,-j,*[-z for e in dd for z in e])
            if best is None or score>best[0]:best=score,actual,[i,j,side,list(map(list,dd)),sorted(C)]
    data=dict(charts=data,example=best[2] if best else None)
    if record:
        (HERE/'two-delete.json').write_text(json.dumps(dict(checked=data,cpu=time.process_time(),peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=1)+'\n')
        if best:(HERE/'two-delete.edges').write_text(''.join(f'{x} {y}\n' for x,y in sorted(best[1])))
    else:
        assert json.loads((HERE/'two-delete.json').read_bytes())['checked']==data
        if best:assert {tuple(map(int,l.split())) for l in (HERE/'two-delete.edges').read_bytes().splitlines()}==best[1]
    print(len(data['charts']),sum(len(r['pairs']) for r in data['charts']),best[0] if best else None,time.process_time())
if __name__=='__main__':run('--record' in sys.argv)
