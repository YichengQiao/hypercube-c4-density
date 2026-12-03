"""Reconcile every quota-mask chart and export the compressed census."""
from groups import *
import itertools
cols=[0]*6;k=0
for x in range(64):
    for j in range(6):
        if not(x>>j&1):
            cols[j]|=3<<k
            k+=2
tone=int("55"*48,16)
def quotas(w):return tuple((c&w).bit_count()for c in cols)
def ternary(w):return (w&tone)+((w>>1)&tone)
def load():
    gs=groups(False)
    sat={}
    for name in ['full','tail']:
        for row in read(name+'.json.gz')['records']:
            assert row[0]not in sat or sat[row[0]]=='?'
            sat[row[0]]=row[1]
    assert sorted(sat)==list(range(len(gs)))and '?'not in sat.values()
    valid={i for i,v in sat.items() if v=='+'}
    parts={}
    for name in ['tri','tri4']:
        for c in read(name+'.json.gz'):
            if c['complete']:
                i=c['id'];assert i in valid and i not in parts
                parts[i]=c['words']
    assert valid-set(parts)=={3110,3517}
    two=read('two.json.gz')
    assert [p['id']for p in two]==[[i,d]for i in [3110,3517]for d in range(len(gs[i][1]))]
    return gs,parts,two
def run():
    gs,parts,two=load()
    good=[];cancel=Counter();freq=Counter();assign={}
    for i,ww in parts.items():
        h,qs=gs[i];f=Counter()
        for w in ww:
            v=int(w,16)
            assert v.bit_count()==246
            q=quotas(v);assert q in qs
            f[qs.index(q)]+=1
        for d,n in f.items():
            good.append((i,d));assign[i,d]=n
    for q in two:
        i,d=q['id'];ww=q['words']
        if not ww:assert q['complete']
        else:
            w=int(ww[0],16)
            assert all(a>=b for a,b in zip(quotas(w),gs[i][1][d]))
            good.append((i,d));assign[i,d]=None
    good.sort()
    for i,d in good:freq[tuple(sorted(gs[i][1][d]))]+=1
    res=dict(groups=len(gs),feasible=len(set(i for i,d in good)),charts=len(good),
             spectra=[list(t)+[freq[t]]for t in specs()],strict_246_trits=sum(len(w)for w in parts.values()),
             pairs=[[i,d,assign[i,d]]for i,d in good])
    print({k:v for k,v in res.items()if k not in ('pairs','spectra')},'spectra',len(freq))
    out=D/'result.json.gz'
    if '--record'in sys.argv:out.write_bytes(gzip.compress(json.dumps(dict(checked=res),separators=(',',':')).encode(),mtime=0))
    else:assert read(out.name)==res
if __name__=='__main__':run()
