"""Audit interval coverage, physical words, and the handoff to Unit91.
Optional --scalar replays every second-stage mask using the uncached worker.
"""
from pathlib import Path
import ast,gzip,json,sys,subprocess
from collections import Counter
D=Path(__file__).resolve().parent
def checked(p):
    return json.load(gzip.open(p))['checked']
def physical(w,n,v):
    assert len(set(w))==len(w)==n
    F=set()
    for e in w:
        x,i=divmod(e,8)
        assert 0<=x<256 and x>>i&1==0
        for j in range(8):
            if i!=j:F.symmetric_difference_update([(x&~(1<<j),(1<<i)|(1<<j))])
    assert len(F)==59 and v in [sum(m>>i&1 for _,m in F)for i in range(8)]
def main():
    report={}
    for sub,v in [('unit',1),('three',3)]:
        p=D/sub
        geo=json.loads((p/'geo.json').read_bytes())['data']
        r=checked(p/'check.gz')
        assert set(r)==set(geo)
        counts=Counter();data=[]
        for key,batches in r.items():
            j=0
            for i,n,q,tail in batches:
                assert i==j and 0<n<=8192 and q[0]<=n
                assert q[3]==[[a-i,b]for a,w,b,c,l in tail]
                for a,w,b,c,l in tail:
                    assert not l and i<=a<i+n
                    physical(w,15,v)
                    data.append([len(data),len(b),*w,*b])
                j+=n
                counts.update(rows=n,roles=q[1],retry=len(tail))
            assert j==geo[key][0]
        if '--scalar' in sys.argv:
            raw=''.join(' '.join(map(str,z))+'\n' for z in data)
            t=subprocess.check_output([sys.argv[sys.argv.index('--scalar')+1],'1','48'],input=raw,text=True)
            for u,z in zip(data,t.splitlines(),strict=True):
                a,b,n=map(int,z.split())
                assert u[:2]==[a,b]
        if v==1:
            W=checked(p/'words.gz')['words']
        else:
            t=checked(p/'tri.gz')['words']
            c=checked(p/'tri-15.gz')
            assert not c['tail'] and c['count']==len(t['15'])
            for w in t['15']:physical(w,15,v)
            W=t['17']
        for w in W:physical(w,17,v)
        plans,left=checked(p/'plans.gz')
        assert sorted(left+[j for cfg,r in plans for j,z in r])==list(range(len(W)))
        if v==1:
            a=(D/'Unit91.lean').read_text(encoding='utf8').split('Nat):=')[1].split('def word')[0]
            assert ast.literal_eval(a.strip())==[W[i] for i in left]
        else:assert not left
        report[sub]=dict(counts,W=len(W),lean=len(left))
    return report
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    print(json.dumps(main(),indent=2))
