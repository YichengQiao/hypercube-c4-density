from pathlib import Path
import gzip,json
J=Path(__file__).resolve().parents[3]
def load(name):return json.loads(gzip.decompress((J/'phase69/near248'/name).read_bytes()))
def near():
    chart=load('classes.json.gz')
    for i,w,_ in load("catalogue.json.gz")['checked']['representatives']:
        holes,_,_=chart[i]
        t=int(holes,16)
        E=[(x,y)for p in range(64)for d in range(6)if not (p>>d&1)for x in (p,p+64)for y in [x+2**d]]
        E=[z for j,z in enumerate(E)if int(w,16)>>j&1]+[(x,x+64)for x in range(64)if not t>>x&1]
        assert len(E)==300
        yield E
def w56():
    for n,w,c in json.loads((J/'phase63/nextfaces/high-five.json').read_bytes()):
        if n==56:yield [n]+[(w>>(16*i))&65535 for i in range(5)]
if __name__=="__main__":
    for E in near():
        for x,y in E:print(x,y)
