"""Verify receipt consistency and coverage of every four-even quota tuple."""
from pathlib import Path
from itertools import combinations_with_replacement
import sys,json
D=Path(__file__).resolve().parent
def read(n):return json.loads((D/(n+'.json')).read_bytes())
def verify():
    old=read('../../phase77/facet/ledger')
    plan={tuple(v['q']):v for v in read('../../phase77/facet/plan')}
    allq=[q for q in combinations_with_replacement(range(40,46),5)
          if sum(q)==209 and q[3]<=43]
    assert allq==list(map(tuple,old['pending']))
    ids=[i for i,q in enumerate(allq) if sum(v%2 for v in q)==1]
    assert ids==[1,2,6,8,13]
    rows=[];total=[0]*10;cost=0;peak=0
    for i in ids:
        q=allq[i]
        results=[read(s+str(i))for s in ('near','group','far')]
        cost+=sum(r['cpu']for r in results)
        peak=max(peak,*[r['peak_kib']for r in results])
        a,b,c=[r['checked']for r in results]
        assert a['q']==list(q)
        shapes=set()
        for d in range(5):
            p=tuple(sorted(x-21-2*(j==d)for j,x in enumerate(q)))
            if min(p)>=18 and max(p)<=22:shapes.add(p)
        assert shapes=={tuple(v[:5])for v in a['low']} and len(shapes)==len(a['low'])
        raw=6144*sum(v[5]+v[7]for v in a['low']for d in range(5)
              if tuple(sorted(x+21+2*(j==d)for j,x in enumerate(v[:5])))==q)
        assert [s['counts'][1]for s in a['streams']]==[raw,plan[q]['mid'],plan[q]['high']]
        n,k,h=map(int,b['text'].split('=>')[1].split())
        assert n==sum(s['counts'][3] for s in a['streams']) and k==n+sum(s['counts'][5]for s in a['streams'])
        assert c['source']==b['sha'] and c['bank']==old['bank']
        z,=c['rows']
        t=z['totals']
        assert z['q']==list(q)+[38] and z['n']==h and z['bank']==plan[q]['far']
        assert t[0]==2*h*z['bank'] and t[6]>=t[7]>=t[8]>=t[9]==0 and z['left']==[]
        rows.append([i,raw+plan[q]['mid']+plan[q]['high'],n,k-n,h,t[7],t[8],t[9]])
        total=[m+n for m,n in zip(total,t,strict=True)]
    print('Recorded CPU, peak individual RSS (KiB)',cost,peak)
    return dict(rows=rows,far_totals=total,pending=[list(q)for i,q in enumerate(allq)if i not in ids])
if __name__=='__main__':
    r=verify()
    if '--record'in sys.argv:(D/'ledger.json').write_text(json.dumps(r,indent=1)+'\n')
    assert r==read('ledger')
    print(r)
