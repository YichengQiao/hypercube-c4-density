"""Separation of a projected slot vector by nonnegative four-dimensional prices."""
from refine import *
from collections import defaultdict
import subprocess
class Pool:
    def __init__(self,exe):
        self.proc=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
        self.profiles=defaultdict(set)
        self.support={}
    def price(self,m,w):
        key=m,tuple(w)
        if key not in self.support:
            self.proc.stdin.write(" ".join(map(str,[m,*w]))+"\n");self.proc.stdin.flush()
            a,v=self.proc.stdout.readline().split();p=tuple(map(int,v));h=int(a)
            assert len(p)==32 and sum(i*j for i,j in zip(w,p))==h
            self.profiles[m].add(p);self.support[key]=h
        return self.support[key]
    def separate(self,m,z,limit):
        if not self.profiles[m]:self.price(m,[1]*32)
        for step in range(limit):
            y=np.array(list(sorted(self.profiles[m])))
            r=linprog(np.r_[-z,1.],A_ub=np.column_stack((y,-np.ones(len(y)))),b_ub=np.zeros(len(y)),
                    A_eq=np.array([[1.]*32+[0.]]),b_eq=[1.],bounds=(0,None),method="highs")
            assert r.success
            if r.fun>=-1.e-7:return None
            from fractions import Fraction
            from math import lcm,gcd
            rationals=[Fraction(v).limit_denominator(2000) for v in r.x[:32]]
            den=lcm(*(v.denominator for v in rationals))
            if den>1500000:den=1500000
            w=np.rint(r.x[:32]*den).astype(int).tolist()
            prev=len(y);h=self.price(m,w)
            if np.dot(z,w)>h+1.e-6:return w,h
            if len(self.profiles[m])==prev:return None
def absorb(rows,faces,cuts):
    loc={(d,v):(q,js) for d,v,q,js in faces}
    for d,v,w,b in cuts:
        _,js=loc[d,v];r=Counter()
        for c,j in zip(w,js):
            if c:r[j]+=c
        rows.append((dict(r),8*b))
def main(exe,limit,rounds):
    idx=2613;m,p,rows,box,names,o=get(idx);faces=list(subfaces(m,p,o,4));f3=list(subfaces(m,p,o,3))
    seeds=json.loads((HERE/"refine2613r.json").read_bytes());absorb(rows,f3,seeds)
    path=HERE/"pricing2613.json";cuts=json.loads(path.read_bytes()) if path.exists() else []
    absorb(rows,faces,cuts);pool=Pool(exe);start=time.monotonic()
    try:
        for t in range(rounds):
            mat,rhs=mkrow(rows)
            sol=linprog(np.zeros(56),A_ub=mat,b_ub=rhs,bounds=box)
            print(t,len(rows),sol.status,"seconds",round(time.monotonic()-start,1),"prices",len(pool.support),flush=True)
            if not sol.success:break
            hits=[]
            for mask,v,q,js in faces:
                ans=pool.separate(q,sol.x[js]/8,limit)
                if ans:
                    w,b=ans;hits.append([mask,v,w,b])
                    if len(hits)==12:break
            cuts.extend(hits);path.write_text(json.dumps(cuts,separators=(",",":"))+"\n")
            if not hits:break
            absorb(rows,faces,hits)
    finally:pool.proc.stdin.close();pool.proc.wait()
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--exe",default="/tmp/q8phase63price");ap.add_argument("--effort",type=int,default=40);ap.add_argument("--rounds",type=int,default=50)
    a=ap.parse_args();main(a.exe,a.effort,a.rounds)
