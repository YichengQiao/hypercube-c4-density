"""Integer-certified LP exclusions on the exact-rank-two five-face frontier."""
from lp_pilot import *
from collections import defaultdict
from scipy.sparse import hstack
from math import gcd
from functools import reduce
from dense5 import orbit
def negativeMasks():
    out=set()
    for path in sorted(D.glob("price10-*.json")):
        for m,n,k,answer in json.loads(path.read_bytes())["rows"]:
            if answer[0]=="NONE":out.update(orbit(m))
    assert len(out)==91440
    return out
class Signed(Matrix):
    def __init__(self,p,axes,tabs,bad):
        super().__init__(p,axes);self.bad=bad;self.tabs=tabs
        self.n=self.mat.shape[0]
        self.aug=hstack((self.mat,csr_matrix(-np.ones((self.n,1)))),format="csc")
        self.c=[0]*112+[1]
        self.nonzero=[]
        for j in range(self.n):
            u,v=self.mat.indptr[j:j+2]
            self.nonzero.append(list(zip(self.mat.indices[u:v].tolist(),self.mat.data[u:v].tolist())))
    def data(self,m):
        bits=[(m>>i)&1 for i in range(32)];rhs=[]
        for d,xs in self.spec:
            if not d:rhs.append(xs[0]);continue
            if d<=5:
                mask=sum(bits[x]<<i for i,x in enumerate(xs))
                if d<=4:b=self.tabs[d][mask]
                else:b=min(112,100+mask.bit_count(),106 if mask in self.bad else 112)
            else:b=min(264,240+sum(bits[x] for x in xs))
            rhs.append(4*b)
        return rhs,[(0,4*(1+(bits[x]|bits[y]))) for x,y in self.box]
    def gap(self,terms,rhs,bounds):
        cc=[0]*112;b=0
        for j,w in terms:
            b+=rhs[j]*w
            for i,c in self.nonzero[j]:cc[i]+=c*w
        return sum(min(0,c*pair[1]) for c,pair in zip(cc,bounds))-b
    def find(self,m):
        rhs,bounds=self.data(m)
        res=linprog(self.c,A_ub=self.aug,b_ub=rhs,bounds=bounds+[(0,None)],method="highs")
        assert res.success
        if res.fun<1.e-7:return None
        mv=[(i,-float(v)) for i,v in enumerate(res.ineqlin.marginals) if v < -1.e-9]
        for scale in (24,120,840,5040,100000,10000000,1000000000):
            terms=[(i,round(v*scale)) for i,v in mv if round(v*scale)]
            if not terms:continue
            d=reduce(gcd,[w for j,w in terms]);terms=[[j,w//d] for j,w in terms]
            gap=self.gap(terms,rhs,bounds)
            if gap>0:return [terms,gap]
        raise RuntimeError("no exact integer certificate")
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--start",type=int,default=0);ap.add_argument("--stop",type=int,default=8);a=ap.parse_args()
    total=time.process_time();groups=json.loads((D/"count.json").read_bytes())["checked"]["classes"]
    front=json.loads(gzip.decompress((D/"five.json.gz").read_bytes()));tabs={d:caps(d) for d in [2,3,4]};bad=negativeMasks()
    for i in range(a.start,a.stop):
        start=time.process_time();rows=[q for q in front if q[0]==i];g=groups[i];mat=Signed(g["space"],g["physical_axes"],tabs,bad)
        cert=[];unresolved=0
        for _,word,n in rows:
            answer=mat.find(int(word,16))
            if answer:cert.append([word,*answer])
            else:unresolved+=1
        data={"group":i,"input":len(rows),"unresolved":unresolved,"certificates":cert,"cpu":round(time.process_time()-start,3)}
        path=D/f"dual-{i}.json.gz";path.write_bytes(gzip.compress(json.dumps(data,separators=(",",":")).encode(),mtime=0))
        print(i,len(rows),len(cert),unresolved,path.stat().st_size,round(time.process_time()-total,3),flush=True)
if __name__=="__main__":main()
