"""Forced AB sites at equality of the disjoint-edge matching bound."""
from coordinates import index
from functools import cache

def matching(a,b,drop=None):
    match={}
    def visit(x,used):
        for d in range(5):
            y=x^(1<<d)
            if y==drop or y in used or not ((a[d]&b[d])>>index(x,d)&1):
                continue
            used.add(y)
            if y not in match or visit(match[y],used):
                match[y]=x
                return True
        return False
    for x in range(32):
        if x!=drop and x.bit_count()%2:
            visit(x,set())
    pairs=sorted(match.items())
    assert len({t for pair in pairs for t in pair})==2*len(pairs)
    return pairs

@cache
def forced(a,b):
    size=len(matching(a,b))
    cert={x:matching(a,b,x)for x in range(32)}
    cert={x:m for x,m in cert.items()if len(m)==size}
    return size,sum(1<<x for x in cert),cert

def bound(row,H,ac):
    links=[forced(row[z:z+5],row[z+10:z+15])for z in (2,7)]
    assert sum(r[0]for r in links)==sum(t.bit_count()for t in row[12:22])-86
    cap=[]
    for x in range(32):
        b,c=[1+(((hole|H)>>x)&1)for hole in row[:2]]
        overlap=sum(1 for j,g in enumerate(ac) if links[j][1]&g&(1<<x))
        cap.append(min(b+c,4-overlap))
    return links,cap
