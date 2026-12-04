from cnf import *
def eligible(e):
    return {f:set(s)for s in INC[e]for f in s if f!=e}
def check(extra=False):
    assert __debug__
    anchor=eligible(0);hist={}
    for e,(u,v)in enumerate(EDGES[1:],1):
        axis=u^v
        d=(u&~(1|axis)).bit_count()
        cap=int(d==2) if axis==1 else (2 if d==1 else int(d==0))
        other=eligible(e)
        if extra and axis!=1 and d==0:cap=2
        both=[x for x in anchor if x in other and anchor[x]!=other[x]]
        for adds in combinations(both,cap+1):
            co={tuple(sorted(eligible(x)[y]))for x,y in combinations(adds,2)if y in eligible(x)}
            if len(co)>int(extra):continue
            known=set()
            for x in adds:known|=(anchor[x]|other[x])-{x}
            assert set(adds)&known or any(set(f)<=known for f in SQ)
        key=f'{"parallel"if axis==1 else "cross"}:{d}'
        hist.setdefault(key,[cap,len(both),0]);hist[key][2]+=1
        assert hist[key][:2]==[cap,len(both)]
    return hist
if __name__=='__main__':print(check())
