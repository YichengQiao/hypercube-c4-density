from probe import *
from itertools import combinations
import gzip
D=Path(__file__).resolve().parent
scale=100000
def run():
    t=time.process_time();proof=[];bestset=None
    for k in [6,5,4,3,2,1]:
        pred={}
        for frozen in combinations(range(8),8-k):
            flex=set(range(8))-set(frozen)
            n,c,r=board(flex);s=optimize(c,r);v=s.getSolution()
            prices={i:round(u*scale)for i,u in zip(r,v.row_dual,strict=True)if round(u*scale)>0}
            load=Counter()
            for i,z in prices.items():
                for j in r[i]:load[j]+=z
            loss=sum(prices.values())-sum(max(0,x-scale)for x in load.values())
            up=n-(loss+scale-1)//scale
            es=old-set(c)|{x for x,y in zip(c,v.col_value)if y<0.49}
            if any(f<=es for f in squares):es=old
            if len(es)<679:es=old
            if len(es)<up:
                h=optimize(c,r,integer=True,cap=2)
                v=h.getSolution()
                es=old-set(c)|{x for x,y in zip(c,v.col_value)if y<0.49}
            assert len(es)==up and not any(f<=es for f in squares)
            if bestset is None or len(es)>len(bestset):bestset=es
            pred[frozen]=(up,len(es))
            proof.append([list(frozen),prices,up,sorted(old^es)])
        print(k,Counter(pred.values()))
    obj=dict(checked=proof,scale=scale,cpu_s=time.process_time()-t)
    (D/'proof.json.gz').write_bytes(gzip.compress(json.dumps(obj).encode(),mtime=0))
    (D/'best.edges').write_text(''.join(f'{i//8} {i//8+(1<<(i%8))}\n'for i in sorted(bestset)),encoding='ascii')
if __name__=='__main__':run()
