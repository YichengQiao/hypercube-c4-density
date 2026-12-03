"""Find or independently check coherent integer exclusions with the six-cube catalogue."""
import argparse, gzip, json, sys, time
from itertools import combinations
from pathlib import Path
from transfer import D, OLD, read, inputs
sys.path.insert(0,str(OLD/'rank2'))
from dual_batch import Signed, caps

def charts_for(mat,space):
    places={}
    for a in range(128):
        if a.bit_count()!=5:continue
        for x in range(128):
            if x&a==0:places[(a,x)]=len(places)
    output={}
    for ds in combinations(range(7),5):
        a=sum(1<<k for k in ds)
        for r in range(128):
            if r&a or min((r^z)&~a for z in space)!=r:continue
            xs=[mat.proj[x] for x in range(128) if x&~a==r]
            output.setdefault(tuple(xs),[]).append(places[a,r])
    for j,(d,xs) in enumerate(mat.spec):
        if d==5:yield j,output[tuple(xs)].pop(0)

class Six(Signed):
    def data(self,m):
        rhs,box=super().data(m)
        for j,idx in self.locations:rhs[j]=4*self.prices[self.chart[idx]]
        return rhs,box

def main():
    p=argparse.ArgumentParser();p.add_argument('--discover',action='store_true');o=p.parse_args()
    start=time.process_time();ind,charts,prices,_=inputs()
    front=read(D/'scalar-open.json.gz');groups=read(OLD/'rank2/count.json')['checked']['classes']
    tabs={d:caps(d) for d in (2,3,4)}
    path=D/'duals.json.gz';old={} if o.discover else {(i,w):[v,gap] for i,w,v,gap in read(path)}
    result=[];surv=[]
    for i,g in enumerate(groups):
        mat=Six(g['space'],g['physical_axes'],tabs,set());mat.prices=prices
        mat.locations=list(charts_for(mat,g['space']))
        for cls,w,n in front:
            if cls!=i:continue
            m=int(w,16);mat.chart=charts[ind[i,w]]
            a=mat.find(m) if o.discover else old.get((i,w))
            if a:
                terms,gap=a;rhs,box=mat.data(m)
                assert all(0<=j<mat.n and isinstance(k,int) and k>0 for j,k in terms)
                assert mat.gap(terms,rhs,box)==gap and gap>0
                result.append([i,w,terms,gap])
            else:surv.append([i,w,n])
        print(i,'removed',len(result),'open',len(surv),flush=True)
    for file,rows in [(path,result),(D/'signed-open.json.gz',surv)]:
        raw=json.dumps(rows,separators=(',',':')).encode()
        if o.discover:file.write_bytes(gzip.compress(raw,mtime=0))
        else:assert gzip.decompress(file.read_bytes())==raw
    print('survivors',len(surv),sum(n*groups[i]['spaces'] for i,w,n in surv),'CPU',round(time.process_time()-start,3),flush=True)
if __name__=='__main__':main()
