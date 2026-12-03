"""Consistency check of recorded quotas, mass, outputs and gap-free shard intervals."""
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
    ids=[i for i,q in enumerate(allq) if sum(v%2 for v in q)>=3]
    assert ids==[0,3,4,5,7,9,10,11,12]
    assert [list(allq[i])for i in ids]==read('../../phase78/facet/ledger')['pending']
    extra=read('opposite')['checked']
    assert extra['source']==old['bank']==read('prep')['checked']['bank']
    assert extra['counts']==[17689,61427425,10952,8736960]
    rows=[];total=[0]*10;cost=peak=wall=0
    for i in ids:
        q=allq[i]
        results=[read(s+str(i))for s in ('near','group')]
        a,b=[r['checked']for r in results]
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
        if i!=11:
            results.append(read('far'+str(i)))
            c=results[-1]['checked']
            assert c['source']==b['sha'] and c['bank']==old['bank']
            z,=c['rows']
            t=z['totals']
            assert z['q']==list(q)+[38] and z['n']==h and z['bank']==plan[q]['far']
            assert t[0]==2*h*z['bank'] and z['left']==[]
        else:
            assert h==802123 and plan[q]['far']==13769280
            end=0
            t=[0]*10
            for j in range(20):
                results.append(read(f'sweep{j}'))
                z=results[-1]['checked']
                assert z['offset']==end and z['size']==min(h-end,40107)
                end+=z['size']
                assert z['fails']==z['tickets']==[]
                # A nonzero complementary bank is required on both sides.
                assert z['totals'][0]==17449344*z['size']
                t=[x+y for x,y in zip(t,z['totals'],strict=True)]
            assert end==h
        assert t[6]>=t[7]>=t[8]>=t[9]==0
        cost+=sum(r['cpu']for r in results)
        peak=max(peak,*[r['peak_kib']for r in results])
        wall+=sum(r['wall']for r in results)
        rows.append([i,raw+plan[q]['mid']+plan[q]['high'],n,k-n,h,t[7],t[8],t[9]])
        total=[m+n for m,n in zip(total,t,strict=True)]
    print('Main CPU, summed wall, peak individual RSS (KiB)',cost,wall,peak)
    return dict(rows=rows,totals=list(map(sum,zip(*rows)))[1:],far_totals=total,pending=[])
if __name__=='__main__':
    r=verify()
    if '--record'in sys.argv:(D/'ledger.json').write_text(json.dumps(r,indent=1)+'\n')
    assert r==read('ledger')
    print(r)

