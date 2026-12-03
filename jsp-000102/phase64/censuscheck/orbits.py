from gluing import *
from collections import Counter
import collections
def run():
    total=cpu();atl={n:json.loads(gzip.decompress((P/f"atlas{n}.json.gz").read_bytes())) for n in (131,132)}
    rows=[];modes=[]
    def add(tag,n,g,label):
        rows.append(" ".join(map(str,[tag,n,*g])));modes.append((tag,n,label))
    for n,book in atl.items():
        for i,(a,b,c,e,h,f,size,mult) in enumerate(book["graphs"]):
            w=[a,b,c,e,h,f];assert sum(v.bit_count() for v in w)==n
            add(1,n,w,(i,size,mult))
        for row in gzip.decompress((P/f"anchored{n}.txt.gz").read_bytes()).splitlines():
            lo,lh,hi,hh,cross=map(int,row.split())
            bot=lo+(lh<<64);top=hi+(hh<<64)
            w=[((bot>>(16*j))&65535)|(((top>>(16*j))&65535)<<16) for j in range(5)]+[cross]
            add(0,n,w,None)
    marked_bytes=(D/'marked43.json').read_bytes()
    assert sha256(marked_bytes).hexdigest()=='b630b28681c43564e04a0b7c88e0e103f4577dfcd4d51dd2a2a6d75864e40f71'
    for w,size in json.loads(marked_bytes):
        add(3,w.bit_count(),[(w>>(32*k))&0xffffffff for k in range(6)],size)
    for j,r in enumerate(atl[132]["graphs"]):
        g=r[:6]
        for k,w in enumerate(g):
            for bit in range(32):
                if w>>bit&1:
                    s=g.copy();s[k]^=1<<bit;add(2,131,s,r[6])
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/"isometry"
        sp.run(["g++","-O3","-march=native","-std=c++20",D/"orbit.cpp","-o",exe],capture_output=True,check=True)
        result=sp.check_output([exe],input=("\n".join(rows)+"\n").encode())
    keys={n:{} for n in atl};spectra={n:{} for n in atl};hole={n:{} for n in atl};marked={n:{} for n in atl};oldmarked={n:{} for n in atl}
    count={n:Counter() for n in atl};deletions=Counter()
    for (tag,n,arg),r in zip(modes,result.splitlines(),strict=True):
        parts=list(map(int,r.split()));key=tuple(parts[:6]);size=parts[6];assert 46080%size==0
        if tag==1:
            idx,oldsize,mult=arg;assert key not in keys[n] and size==oldsize
            extend=parts[7];keys[n][key]=(size,mult,extend)
            if n==132:assert extend==0
            spec=tuple(sorted(u.bit_count() for u in key))
            a,b=spectra[n].get(spec,(0,0));spectra[n][spec]=(a+1,b+size)
            for d,canonical in enumerate(parts[8:14]):hole[n].setdefault(canonical,[idx,d])
            for j in range(14,len(parts),7):
                mkey=tuple(parts[j:j+6]);markedsize=parts[j+6];assert marked[n].setdefault(mkey,markedsize)==markedsize
        elif tag==0:assert len(parts)==7 and key in keys[n];count[n][key]+=1
        elif tag==2:assert len(parts)==7 and key in keys[131];deletions[key]+=arg
        elif tag==3:assert key not in oldmarked[n] and size==arg;oldmarked[n][key]=size
    mass=0;summary={}
    for n,b in atl.items():
        assert count[n]=={k:v[1] for k,v in keys[n].items()}
        assert b['spectra']==[[list(s),v[0],v[1]] for s,v in sorted(spectra[n].items())]
        assert b['crossing_masks']==[[m,*ref] for m,ref in sorted(hole[n].items())]
        assert oldmarked[n]==marked[n]
        hist=Counter()
        for key,(size,mult,ext) in keys[n].items():
            hist[ext]+=size
            if n==131:
                assert deletions[key]==size*ext
                mass+=size*ext
        summary[n]=dict(classes=len(keys[n]),labelled=sum(r[0] for r in keys[n].values()),
            spectra=len(spectra[n]),crossing_mask_classes=len(hole[n]),marked_classes=len(marked[n]),marked_labelled=sum(marked[n].values()),
            maximal_labelled=hist[0],maximal_orbits=sum(v[2]==0 for v in keys[n].values()),
            extension_spectrum=dict(sorted(hist.items())),anchored_rows=sum(count[n].values()))
    assert mass==132*summary[132]['labelled']
    summary['delete_add_incidence_mass']=mass;summary['per_class_incidence_identities']=len(keys[131])
    cost=dict(cpu_s=round(cpu()-total,3),peak_KiB=max(resource.getrusage(w).ru_maxrss for w in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    finish('orbit',summary,cost,'--record' in sys.argv);print(summary,cost,flush=True)
if __name__=="__main__":run()

