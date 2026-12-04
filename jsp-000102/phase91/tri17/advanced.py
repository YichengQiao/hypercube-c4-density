from sweep91 import *
from collections import Counter
def sparse(z):
    s=Counter(int(q)%8 for q in z.split())
    c=s.most_common(1)[0]
    return c[0] if c[1]>=14 else 8
def main(t,k,cfg):
    st=cpu();w=W(t);ids=load(t/f'p{k-1}.gz')['checked'][2]
    q=[i for i in ids if sparse(w[i])==8]
    a=work(t,w,q,cfg);rs=dict(a[1]);a[1]=[[i,rs.get(i,[])]for i in ids]
    a[2]=[i for i,r in a[1]if not fuse.good(cfg,r)]
    out=t/f'p{k}.gz';assert not out.exists()
    store(out,dict(checked=a,cpu=cpu()-st))
    print('tested, skipped, unresolved, CPU',len(q),len(ids)-len(q),len(a[2])-len(ids)+len(q),cpu()-st)
if __name__=='__main__':main(Path(sys.argv[1]),int(sys.argv[2]),list(map(int,sys.argv[3:7])))
