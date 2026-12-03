from pathlib import Path
import sys,json,gzip
from hashlib import sha256
d=Path(__file__).resolve().parent
up=d.parents[1]/"phase63/nextfaces"
sys.path.insert(0,str(up/"fullpilot"))
import model as raw
source=(up/"remaining.json.gz").read_bytes()
assert sha256(source).hexdigest()=="659c7a97616e2fd19869df628661f71e4f082599110992a95ac30c84bbe78ce5"
data=json.loads(gzip.decompress(source))
keep={s for g,s,n in data if g==6}
assert len(data)==3258 and len(keep)==30
def rows():
    out={}
    for i,(gid,seed,orbit,m) in enumerate(raw.base()):
        if seed not in keep:continue
        cuts=[]
        for axes,cells in raw.faces():
            if len(axes)!=4: continue
            masks=[sum((m>>x&1)<<j for j,x in enumerate(v)) for v,e in cells]
            caps=[raw.capacities()[4][s] for s in masks]
            if sum(caps)==340: cuts.append((axes,masks,caps))
        if cuts:out[i]=(gid,seed,orbit,m,cuts)
    assert list(out)==[6,12,14,19,20,24,35,36] and all(len(z[-1])==1 for z in out.values())
    return out
if __name__=="__main__":
    for i,(gid,seed,orbit,m,cuts) in rows().items():print(i,gid,seed,orbit,[(a,h,c) for a,h,c in cuts])

