"""Replay all signed exclusions against independently rebuilt physical orbits, using integers."""
import gzip,json,time,sys,argparse
from pathlib import Path
from collections import Counter
from itertools import permutations
from transfer import D, OLD, read, inputs
sys.path.insert(0,str(OLD/'rank2'))
from dual_check import Physical,caps

def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');o=p.parse_args()
    start=time.process_time();ind,charts,prices,_=inputs()
    orig=read(OLD/'nextfaces/remaining.json.gz')
    first=read(D/'scalar-open.json.gz')
    mats={};groups=read(OLD/'rank2/count.json')['checked']['classes'];tabs={d:caps(d) for d in (2,3,4)}
    canonical={}
    # For the masks actually queried, generate B5 by a translation and adjacent swaps.
    # Cache just encountered representatives' translated and permuted normalized forms.
    steps=[[x^1 for x in range(32)]]+[[x^(3<<i) if ((x>>i)^(x>>(i+1)))&1 else x for x in range(32)] for i in range(4)]
    tables=[[[sum(1<<perm[8*k+j] for j in range(8) if b>>j&1) for b in range(256)] for k in range(4)] for perm in steps]
    def rep(w):
        if w in canonical:return canonical[w]
        done={w};q=[w]
        for x in q:
            for a,b,c,d in tables:
                y=a[x&255]|b[x>>8&255]|c[x>>16&255]|d[x>>24&255]
                if y not in done:q.append(y);done.add(y)
        r=min(done);canonical.update(dict.fromkeys(done,r));return r
    negative=set()
    for i,w,terms,gap in read(D/'duals.json.gz'):
        if i not in mats:mats[i]=Physical(groups[i])
        m=int(w,16);mat=mats[i];coeff=Counter();total=0
        assert (i,w) not in negative and len({j for j,k in terms})==len(terms)
        for j,k in terms:
            assert 0<=j<len(mat.rows) and type(k)==int and k>0
            xs,dim,v=mat.rows[j]
            for slot,weight in xs:coeff[slot]+=k*weight
            if dim==0:rhs=v[0]
            else:
                holes=sum((m>>val&1)<<bit for bit,val in enumerate(v))
                if dim<=4:ub=tabs[dim][holes]
                elif dim==5:ub=prices[rep(holes)]
                else:ub=min(264,240+holes.bit_count())
                rhs=4*ub
            total+=rhs*k
        lower=sum(c*4*(1+((m>>mat.ends[j][0]|m>>mat.ends[j][1])&1)) for j,c in coeff.items() if c<0)
        assert lower-total==gap>0;negative.add((i,w))
    result=[r for r in first if tuple(r[:2]) not in negative]
    assert len(result)+len(negative)==len(first) and result==read(D/'signed-open.json.gz')
    fixed={tuple(r[:2]) for r in read(D.parent/'fixed/remaining.json.gz')}
    common=[r for r in result if tuple(r[:2]) in fixed]
    cert={'v2':len(orig),'scalar_removed':len(orig)-len(first),'coherent_removed_after_scalar':len(negative),
        'fixed_new_after_census':len(result)-len(common),'remaining':len(common),'labelled':sum(n*groups[i]['spaces'] for i,w,n in common),
        'groups':[[i,sum(1 for k,w,n in common if k==i),sum(n*g['spaces'] for k,w,n in common if k==i)] for i,g in enumerate(groups)]}
    for f,rows in [('remaining.json.gz',common),('coverage.json',cert)]:
        raw=json.dumps(rows,separators=(',',':')).encode();path=D/f
        if o.record:path.write_bytes(gzip.compress(raw,mtime=0) if f.endswith('gz') else raw+b'\n')
        else:assert read(path)==rows
    print(cert,'cpu',round(time.process_time()-start,3),flush=True)
if __name__=='__main__':main()
