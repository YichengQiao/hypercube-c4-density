"""Signed five-axis changes of frame, with an optional heavy-layer exchange."""
from itertools import permutations
from pathlib import Path
import gzip,json
D=Path(__file__).resolve().parent
PERMS=list(permutations(range(5)))

def read(p):
    return json.loads(gzip.decompress((D/p).read_bytes()))

def far():
    rows=read('../../phase70/adj/far4.json.gz')['checked']['rows']
    return [r for r in rows if r[22].bit_count()+r[23].bit_count()==43]

def image(x,p,t):
    return t^sum(1<<j for a,j in enumerate(p)if x>>a&1)

def inverse(mask,p,t):
    return sum(1<<x for x in range(32) if mask>>image(x,p,t)&1)

def index(x,d):
    return x%(1<<d)+(x>>(d+1)<<d)

def pull(sheets,p,t,flip):
    out=[]
    for s in range(2):
        for d,u in enumerate(p):
            w=sheets[5*(s^flip)+u]
            out.append(sum(1<<index(x,d) for x in range(32)
                           if not x>>d&1 and w>>index(image(x,p,t),u)&1))
    return out
