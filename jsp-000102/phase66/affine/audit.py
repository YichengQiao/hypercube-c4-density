"""Check every chart against geometric vertices; run fully prescribed good and bad graphs."""
from fast import *
from extension import read_pool,elist,audit_edges
def put(x,i):
    b=(1<<i)-1
    return (x&b)|((x&~b)<<1)
def edge_id(u,v):
    d=u^v;assert d.bit_count()==1
    k=d.bit_length()-1
    return 64*k+(u% (1<<k))+((u>>(k+1))<<k)
def run(save):
    start=cost();result=[];d=read_pool(0)
    h=sum(1<<(i-1) for i in d if i<=64)
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'control';sp.run(['g++','-O3','-std=c++20','-march=native','-include','cinttypes','-Wno-return-type',D/'fast.cpp','-o',exe],check=True)
        for i,g in enumerate(roots):
            for tri,cs in zip(L.triples,L.chart(g)):
                slots=[];points=[]
                for w,p,loc,mp in cs:
                    v=[e-384 for e in mp[24:]];points+=v;slots.extend(mp)
                    assert loc==tuple(x%64 for x in v[:8])
                    mw=0
                    for k in range(4):
                        for pos in range(8):
                            x=put(pos,k);a,b=v[x],v[x|(1<<k)];q=edge_id(a,b)
                            if k<3:assert q==mp[8*k+pos] and q//64 in tri
                            else:assert q//64==6
                            if g[q//64]>>(q%64)&1:mw|=1<<(8*k+pos)
                    assert mw==w
                assert sorted(points)==list(range(128))
                assert sorted(slots)==[v for v in range(512) if v>=384 or v//64 in tri]
            orig=chart(i).splitlines();at=0;minslack=100
            for tri,cs in zip(L.triples,L.chart(g)):
                goal=int(orig[at])-21;orig[at]=str(goal);at+=9
                minslack=min(minslack,sum(caps[w][L.bit8(h,loc)] for w,p,loc,mp in cs)-goal)
            near={tuple(sorted((put(x,k),put(x,k)^(1<<k)))) for k in range(7) for x in range(64) if g[k]>>x&1}
            model=d|{449+x for x in range(128) if x.bit_count()%2==0}
            ns,good=audit_edges(elist(i,model));assert ns==[85]*6+[88,64] and good[-1]==0
            both=next((a,b) for a,b in sorted(near) if
                (a+128,b+128) in set(map(tuple,elist(i,model))))
            a,b=both
            missing=next(449+x for x in (a,b) if 449+x not in model)
            drop=next(v for v in sorted(model) if v>=449 and v not in {449+a,449+b})
            bad=(model-{drop})|{missing}
            ns,broken=audit_edges(elist(i,bad));assert ns==[85]*6+[88,64] and broken[-1]>0
            for t,truth in enumerate((model,bad)):
                yes=[sum(1<<j for j in range(64) if 65+64*k+j in truth) for k in range(8)]
                no=[((1<<64)-1)^z for z in yes]
                orig.append(' '.join(map(str,(t,h,1,minslack,*yes,*no))))
            o=sp.run([exe,'3','35','150','3','64','fixed'],input=('\n'.join(orig)+'\n').encode(),check=True,capture_output=True)
            out=o.stdout.splitlines();assert len(out)==1 and int(out[0].split()[0])==0
            result.append([i,list(both),good[-1],broken[-1],minslack])
    commit('audit',dict(geometric_charts=3200,roots=result),meter(start),save)
    print('3200 chart cells; 20 intact and 20 corrupted graphs',meter(start))
if __name__=='__main__':run('--record' in sys.argv)
