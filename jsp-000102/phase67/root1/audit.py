"""Independently count the Boolean language of every used optimal-word diagram."""
from common import *
import diagram as dg
import itertools
from functools import cache
def cube_rules(w,m):
    def rm(x,d):
        return (x&((1<<d)-1))|((x>>(d+1))<<d)
    def side(x,d):
        if d==4:return 24+x%16
        if x<16:return bool(w>>(8*d+rm(x,d))&1)
        if d==3:return not(m>>(x%8)&1)
        return 8*d+rm(x%16,d)
    live=[]
    for a,b in itertools.combinations(range(5),2):
        for x in range(32):
            if x&((1<<a)|(1<<b)):continue
            raw=[side(x,a),side(x,b),side(x^(1<<a),b),side(x^(1<<b),a)]
            if any(x is False for x in raw):continue
            var=sum(1<<v for v in raw if type(v) is int);assert var
            live.append(var)
    return tuple(sorted(set(live)))
def audit(save):
    start=cost();rs=[r for r in front() if r[-1]==0];keys=sorted({(w,m) for j,h,n,g in rs for _,_,cs in ts(1,h,2) for w,m,p,mp in cs})
    extra=next(h for j,h,n,g in rs if j==515240)
    keys=sorted(set(keys)|{(w,m) for _,_,cs in ts(1,extra,4) for w,m,p,mp in cs})
    dg.TABLE=dg.tabulate(keys);dg.diagram.cache_clear();details=[];negative=0
    for w,m in keys:
        words=dg.TABLE[w,m];units,nds,last=dg.diagram(w,m)
        positions=[j for j in range(40) if not any(u==j for u,b in units)]
        level={j:k for k,j in enumerate(positions)}
        def accepts(y):
            if any((y>>j&1)!=v for j,v in units):return False
            v=last
            while v>0:
                j,lo,hi=nds[v-1];v=hi if y>>j&1 else lo
            return v==0
        @cache
        def models(v,z):
            if v<0:return 0
            if v==0:return 1<<(len(positions)-z)
            j,lo,hi=nds[v-1];q=level[j];assert q>=z
            return (1<<(q-z))*(models(lo,q+1)+models(hi,q+1))
        f=cube_rules(w,m)
        assert len(set(words))==len(words)==models(last,0)
        for y in words:assert y.bit_count()==caps[w][m] and accepts(y) and all(y&s!=s for s in f)
        y=words[0];assert not accepts(y&(y-1));negative+=1
        details.append([w,m,len(words),len(nds),len(f)])
    info=dict(tables=len(keys),optimal_words=sum(r[2] for r in details),rejected_suboptimal=negative,data=details)
    commit('diagram-audit',info,start,save);print(info['tables'],info['optimal_words'],meter(start),flush=True)
if __name__=='__main__':audit('--record' in sys.argv)
