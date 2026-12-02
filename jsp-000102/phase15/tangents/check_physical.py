"""Re-price every four-cube using the recentered square products directly."""
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import argparse
import json
import os
import sys
import time
os.environ["OPENBLAS_NUM_THREADS"]="1"
HERE=Path(__file__).resolve().parent
JSP=HERE.parents[1]
if sys.platform=="linux":sys.path.append(str(JSP/"phase9/upper/.deps"))
sys.path.insert(0,str(JSP/"phase13/edge"))
sys.path.insert(0,str(JSP/"phase13/structure"))
import cubic
import pair_gram
from root_forms import np,UNIT,physical_edges,audit


def read(path):return json.loads(path.read_bytes())


def luts(flexible=False):
    src=read(JSP/"phase13/structure/joint.json");w=read(HERE/"witness.json")
    Q=w["grid"];assert Q>0 and UNIT%Q**2==0 and not src["simple"]
    centres=iter(w["centres"]);groups=[[],[]]
    for b,mark,*rest in src["cubic"]:
        *z,coef=rest
        a=next(centres);groups[b].append((mark,[Q*v-a for v in z],coef))
    vertex=[]
    for coef,z in src["vertex"]:
        a=next(centres);vertex.append((coef,[Q*v-a for v in z]))
    assert next(centres,None) is None
    if flexible:
        new=read(HERE/"flex-witness.json")
        assert new["grid"]==Q and len(new["vectors"])==67
        vec=iter(new["vectors"]);groups=[[],[]]
        for b,mark,*rest in src["cubic"]:
            z=next(vec);assert len(z)==8 and all(type(x)is int and abs(x)<=128*Q for x in z)
            groups[b].append((mark,z,rest[-1]))
        vertex=[]
        for coef,_ in src["vertex"]:
            z=next(vec);assert len(z)==9 and all(type(x)is int and abs(x)<=128*Q for x in z)
            vertex.append((coef,z))
    factor=UNIT//Q**2
    c=[]
    for g in groups:
        for t in cubic.TRIPLES:
            rev=tuple(cubic.SWAP[k] for k in t)
            v=0
            for t2 in (t,rev):
                for a,j,k in permutations(t2):
                    v+=sum(coef*z[j]*z[k] for mark,z,coef in g if a==mark)
            c.append(factor*v)
    v=[factor*sum(coef*z[i]*z[j] for coef,z in vertex) for i in range(9) for j in range(9)]
    return c,v


def run(flexible=False):
    start=time.process_time()
    m,f,_=audit.labelled_catalogue()
    prices,_=audit.orbit_prices(JSP/"phase12/faceprice/lp-witness.json")
    cubicfee,vertexfee=luts(flexible)
    def limbs(values):return [np.array(x,dtype=np.int64) for x in zip(*(divmod(k,UNIT) for k in values))]
    ph,pl=limbs(prices);ch,cl=limbs(cubicfee);vh,vl=limbs(vertexfee)
    assert 8*max(abs(int(x)) for x in ph)+32*max(abs(int(x)) for x in ch)+48*max(abs(int(x)) for x in vh)+88<2**63
    assert 88*UNIT<2**63
    best={}
    for lo in range(0,len(m),100000):
        mm=m[lo:lo+100000];ff=f[:,lo:lo+100000]
        high=ph[ff].sum(axis=0);low=pl[ff].sum(axis=0)
        for k in cubic.oriented_codes(mm):high-=ch[k];low-=cl[k]
        for k in pair_gram.square_pairs(mm):high-=vh[k];low-=vl[k]
        high+=low//UNIT;low%=UNIT
        ids=np.zeros(len(mm),dtype=np.uint32)
        for u in range(16):
            bits=np.uint32(sum(1<<i for i,e in enumerate(physical_edges()) if u in e))
            ids+=(np.array([17**j for j in range(5)],dtype=np.uint32))[np.bitwise_count(bits&mm)]
        keys,index=np.unique(ids,return_inverse=True)
        hi=np.full(len(keys),2**63-1,dtype=np.int64);np.minimum.at(hi,index,high)
        tie=high==hi[index]
        lowmin=np.full(len(keys),UNIT,dtype=np.int64);np.minimum.at(lowmin,index[tie],low[tie])
        for key,a,b in zip(keys,hi,lowmin,strict=True):
            h=tuple(int(key)//17**j%17 for j in range(5))
            value=int(a)*UNIT+int(b)
            best[h]=min(value,best.get(h,value))
    expected={tuple(row[:5]):int(row[5]) for row in read(HERE/("flex-profiles.json" if flexible else "profiles.json"))}
    assert best==expected and len(best)==828
    return dict(masks=len(m),degree_histograms=len(best),cpu_s=time.process_time()-start)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--out",type=Path);p.add_argument("--flex",action="store_true");a=p.parse_args();r=run(a.flex)
    if a.out:a.out.write_text(json.dumps(r,indent=2)+"\n")
    print(r)
