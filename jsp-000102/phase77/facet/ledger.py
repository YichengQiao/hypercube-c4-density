"""Cheap consistency and independent placement-mass checks. No GPU is used."""
from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent
def read(n):return json.loads((D/(n+'.json')).read_text())
def group(q):
    a,b,c,d,e=q
    if a<39:return 'chamber'
    if a==b==39:return 'twins'
    if (a,b)==(39,40):return 'forty'
    if d>=44:return 'upper'
    if a==39:return 'odd39' if all(v%2 for v in q)else 'split39'
    return 'pending'
def verify():
    src=read('plan')
    domain={tuple(r['q']):r for r in src}
    assert len(src)==len(domain)==48 and all(sum(q)==209 and sorted(q)==list(q) for q in domain)
    data=[('twins','pack',[6,7]),('forty','extra',[8,9,10]),
          ('upper','up',[11,12]),('split39','mix',[13,14,15]),('odd39','odd',[16,17,18])]
    totals=[0]*10;cost=[];rows=[];bank=None
    for name,packed,ids in data:
        a,b=read(name),read(packed)
        cost.append([name,a['cpu'],b['cpu'],max(a['peak_kib'],b['peak_kib'])])
        want={q for q in domain if group(q)==name}
        # Each marked-25 132 placement has one distinguished ordinary axis
        # (23). Each of its five positions has 6,144 labelled placements.
        shapes={tuple(row[:5]):row[5]+row[7]for row in a.get('low',[])}
        if name=='twins':shapes={(18,18,22,22,22):20115}
        if name=='forty':shapes={(18,19,21,22,22):65791}
        allshapes=set()
        for q in want:
            for j in range(5):
                v=tuple(sorted(x-21-2*(i==j) for i,x in enumerate(q)))
                if min(v)>=18 and max(v)<=22: allshapes.add(v)
        assert allshapes==set(shapes)
        mass=6144*sum(n for p,n in shapes.items() for j in range(5)
                       if tuple(sorted(x+21+2*(i==j) for i,x in enumerate(p)))in want)
        expected=[mass,*[sum(domain[q][label]for q in want)for label in ['mid','high']]]
        actual=[0,0,0]; agg=[0]*4
        for ix,r,z in zip(ids,a['checked'],b['checked'],strict=True):
            assert r.get('tag',ix)==z[0]==ix
            cls=0 if ix in (6,8,13,16) else 1 if ix in (9,11,14,17) else 2
            k,count,partial,pairs,_,slack=r['counts']
            assert k==6+(cls==2) and count>=partial>=pairs>=slack
            actual[cls]+=count
            n,trials,size=map(int,z[1].split('=>')[1].split())
            assert n==pairs and trials==pairs+slack and trials>=size
            c=read('pack'+str(ix))['checked']
            if bank is None:bank=c['bank']
            assert c['bank']==bank and z[2]==c['source']
            assert sum(row['n']for row in c['rows'])==size
            for row in c['rows']:
                q=tuple(row['q'][:5]);t=row['totals']
                assert row['q'][5]==38 and q in want and row['bank']==domain[q]['far']
                assert t[0]==2*row['bank']*row['n'] and t[-1]==0 and row['left']==[]
                totals=[i+j for i,j in zip(totals,t,strict=True)]
            agg=[x+y for x,y in zip(agg,[count,pairs,slack,size])]
        assert expected==actual,(name,expected,actual)
        rows.append([name,len(want),*agg])
    ans=dict(bank=bank,chamber=sum(group(q)=='chamber'for q in domain),rows=rows,totals=totals,
        pending=[list(q) for q in domain if group(q)=='pending'])
    print("CPU and max recorded child RSS by sector",cost)
    print("Aggregate CPU",sum(r[1]+r[2]for r in cost))
    return ans
if __name__=='__main__':
    r=verify()
    if '--record'in sys.argv:(D/'ledger.json').write_text(json.dumps(r,indent=1)+'\n')
    assert r==read('ledger')
    print(r)
