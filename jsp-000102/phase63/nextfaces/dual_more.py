"""Sum the new local five-cube inequalities on the 3,302-class scalar frontier."""
from pathlib import Path
import argparse,gzip,json,sys,time
P=Path(__file__).resolve().parent
R=P.parent/"rank2";sys.path.insert(0,str(R))
from dual_batch import Signed,negativeMasks,orbit,caps
def prices():
    table={m:106 for m in negativeMasks()}
    for file,statusIndex in (("tested.json",4),("both.json",3)):
        for row in json.loads((P/file).read_bytes())["checked"]["rows"]:
            if row[statusIndex]=="NONE":
                for s in orbit(row[0]):table[s]=min(table.get(s,112),row[1]-1)
    return table
class Refined(Signed):
    def data(self,m):
        bits=[(m>>i)&1 for i in range(32)];rhs=[]
        for d,xs in self.spec:
            if not d:rhs.append(xs[0]);continue
            if d<=5:
                s=sum(bits[x]<<i for i,x in enumerate(xs))
                b=self.tabs[d][s] if d<=4 else min(self.bad.get(s,112),100+s.bit_count())
            else:b=min(264,240+sum(bits[x] for x in xs))
            rhs.append(4*b)
        return rhs,[(0,4*(1+(bits[x]|bits[y]))) for x,y in self.box]
def main():
    groups=json.loads((R/"count.json").read_bytes())["checked"]["classes"]
    fr=json.loads(gzip.decompress((P/"combined-open.json.gz").read_bytes()))
    assert len(fr)==3302
    tab={d:caps(d) for d in (2,3,4)};bank=prices();t=time.process_time();records=[]
    for i,g in enumerate(groups):
        model=Refined(g["space"],g["physical_axes"],tab,bank)
        for j,w,n in fr:
            if j==i:
                price=model.find(int(w,16))
                if price:records.append([i,w,*price])
        print(i,len(records),round(time.process_time()-t,3),flush=True)
    data={"certificates":records,"cpu_s":round(time.process_time()-t,3)}
    (P/"weighted.json.gz").write_bytes(gzip.compress(json.dumps(data,separators=(",",":")).encode(),mtime=0))
if __name__=="__main__":main()
