"""Count prospective placements only, without pairing a single prism."""
from ledger import *
want={tuple(r['q']):r for r in read('plan') if group(r['q'])=='pending' and min(r['q'])==40}
shapes={tuple(row[:5]):row[5]+row[7]for row in read('../../phase74/marked128/coresfull')['checked']['rows']}
for row in read('parity')['checked'][1:]:
    shapes.setdefault(tuple(row[:5]),(row[5]+7679)//7680)
print('Lower estimate for 128. Exact for the other two classes.')
xs=[]
for q,r in want.items():
    needed={tuple(sorted(x-21-2*(i==j)for i,x in enumerate(q)))for j in range(5)}
    needed={p for p in needed if max(p)<=22 and min(p)>=18}
    assert needed<=shapes.keys(),needed-shapes.keys()
    total=6144*sum(shapes[p]for p in needed for j in range(5)
        if tuple(sorted(x+21+2*(i==j)for i,x in enumerate(p)))==q)
    xs.append([q, total, r['mid'],r['high'],r['far']])
for r in xs:print(*r)
print(len(xs),*[sum(r[i]for r in xs)for i in range(1,4)])
