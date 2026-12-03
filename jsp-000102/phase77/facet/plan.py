from pathlib import Path
import collections,itertools,gzip,sys,json,struct
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path.insert(0,str(J/'phase75/near'))
from pilot247 import setup
sys.path.insert(0,str(J/'phase74/high130'))
from counts import load,analyse
sys.path.insert(0,str(J/'phase74/direct'))
from bank import bank
def plan():
 qs,vs=setup()
 rows=json.loads((J/'phase74/near129/atlas.json').read_text())['checked']['hist']
 mid=collections.Counter()
 for z,n in rows.items():
    t=list(map(int,z.split('-')))
    for u,v in vs[1].items():
        if u[-1]!=25:continue
        q=tuple(sorted(a+b for a,b in zip(u,t)))
        if q in qs:mid[q]+=n*v
 hi,lo,_=load()
 _,high=analyse(hi,lo,qs)
 def num(q):return high['-'.join(map(str,q))]
 out=[dict(q=list(q),mid=mid[q],high=num(q),far=bank([q+(38,)])[2])for q in sorted(qs)]
 for i,r in enumerate(out):print(i,''.join(str(x)+' 'for x in r['q']),r['mid']//10**6,r['high']//10**6,r['far']//1000)
 print(sum(mid.values()),sum(high.values()))
 return out
if __name__=='__main__':
 ans=plan()
 path=D/'plan.json'
 if '--record'in sys.argv:path.write_text(json.dumps(ans,indent=1)+'\n')
 assert ans==json.loads(path.read_text())
