"""Exhibit one bond incompatible with simultaneously saturated joining counts."""
from all_sites import read,bound
from sites import index

def conflict(room,low,ac):
    ab,cap=bound(tuple(room),low,ac)
    choices=[]
    for x in range(32):
        bits=[]
        for m in range(16):
            if m.bit_count()!=cap[x]:
                continue
            if any((m>>(2*j))&3==3 and not (h|low)>>x&1 for j,h in enumerate(room[:2])):
                continue
            if any(ab[j][1]&ac[j]&(1<<x)and (m>>j)&5==5 for j in (0,1)):
                continue
            bits.append(m)
        choices.append(bits)
    for d in range(5):
        need=85-sum(v.bit_count()for v in room[2+d::5])
        if need!=20:
            continue
        for x in range(32):
            if x>>d&1:
                continue
            y=x+(1<<d)
            k=1+(low>>x&1)+(low>>y&1)
            bond=sum(1<<s for s in range(4)if room[12+5*s+d]>>index(x,d)&1)
            def supported(a,b):
                overlaps=a&b&bond
                return 2-((overlaps&3)|(overlaps>>2)).bit_count()>=k
            if not any(supported(a,b)for a in choices[x]for b in choices[y]):
                return [d,x,y,k,bond,choices[x],choices[y]]
    return None

if __name__=='__main__':
    ties=0
    rows=read('sites.json.gz')
    for r,h,j,t,b in rows:
        assert t>=b
        if t==b:
            cert=conflict(r,h,j)
            assert cert
            print(cert)
            ties+=1
    assert len(rows)==448 and ties==8
