"""Independent physical count using 1,792-bit incidence columns."""
from itertools import combinations
from collections import Counter
import json,gzip,hashlib,time,sys
from pathlib import Path
D=Path(__file__).resolve().parent
def check():
    out=[[0,0]]
    for n in range(1,9):
        p=out[-1];m=len(p)-1
        q=[max(p[u]+p[s-u]+min(u,s-u)
               for u in range(max(0,s-m),min(s,m)+1)) for s in range(2*m+1)]
        assert q==[sum(x.bit_count()for x in range(s)) for s in range(2*m+1)]
        out.append(q)
    axes=[0]*8
    slots=[0]*2048
    t=1
    for a,b in combinations(range(8),2):
        for x in range(256):
            if x>>a&1 or x>>b&1:continue
            for i,j in ((a,b),(b,a)):
                axes[i]|=t
                slots[8*x+i]|=t
                slots[8*(x+2**j)+i]|=t
            t<<=1
    assert t==2**1792 and Counter(e.bit_count()for e in slots)=={0:1024,7:1024}
    obj=json.load(gzip.open(D/'geometry.gz'))
    def stats(ws):
        h=hashlib.sha256();count=Counter()
        for v,w in ws:
            assert len(w)==len(set(w)) and len(w)in (19,21)
            r=0
            for e in w:
                assert 0<=e<2048 and slots[e]
                r^=slots[e]
            assert r.bit_count()==59 and min((a&r).bit_count()for a in axes)==v
            h.update(r.to_bytes(224,'little'))
            count[v,len(w)]+=1
        return dict(histogram=[[v,k,n] for (v,k),n in sorted(count.items())],sha=h.hexdigest())
    return dict(charts=stats((k[0],r[1:])for k,rs in obj['trace']for r in rs if r[0]=='word'),
                retained=stats(obj['words']))
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    st=time.process_time();r=check();f=D/'cards.json'
    if '--record'in sys.argv:f.write_text(json.dumps(r,indent=2)+'\n')
    else:assert json.loads(f.read_bytes())==r
    print(r,'CPU',time.process_time()-st)
