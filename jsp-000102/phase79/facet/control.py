from pathlib import Path
from collections import defaultdict
from hashlib import sha256
import sys,json
D=Path(__file__).resolve().parent
def test(d,legacy=None):
    file=D/'order.json'
    ref=json.loads((D.parents[1]/'phase78/facet/near1.json').read_text())['checked']['streams']
    current=json.loads((D/'near1.json').read_text())['checked']['streams']
    for a,b in zip(ref,current,strict=True):
        name=str(a['tag'])+'.out'
        x=(d/name).read_bytes()
        assert sha256(x).hexdigest()==b['sha']
        rows=x.splitlines(keepends=True)
        if rows:
            if legacy is not None:
                ids=defaultdict(list)
                for i,v in enumerate(rows):ids[v].append(i)
                order=[ids[z].pop() for z in (legacy/name).read_bytes().splitlines(keepends=True)]
                file.write_text(json.dumps(order))
            order=json.loads(file.read_text())
            assert sorted(order)==list(range(192)) and len(rows)==192
            x=b''.join(rows[i] for i in order)
        assert sha256(x).hexdigest()==a['sha']
    print("Three physical streams identical up to ordering.")
if __name__=='__main__':test(*map(Path,sys.argv[1:]))

