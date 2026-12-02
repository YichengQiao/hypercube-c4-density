"""Raw endpoint-and-corner weights with the remaining covered-face parity clauses."""
from pathlib import Path
import gzip,hashlib,json,sys

HERE=Path(__file__).resolve().parent
DATA=HERE/'source'
if DATA.exists():
    sys.path.insert(0,str(DATA))
    INPUT=DATA/'words.gz'
    BOOK=DATA/'counts.json'
else:
    sys.path.insert(0,str(HERE.parents[1]/'phase57/spins'))
    INPUT=HERE.parent/'adjacent/g9-16-k4-r.txt.gz'
    BOOK=HERE.parent/'adjacent/counts.json'
import physical

WORD_SHA='849fa818a1eb8a07983f3a6771009fac503cb6ba6b8e52a9960c2c85658d8324'
BOOK_SHA='3eafa3faa4fd33053d0d444608e5de23b99ea185deba9626903bd124048cb6b2'
def sha(b):return hashlib.sha256(b).hexdigest()
def short(obj):return (json.dumps(obj,separators=(',',':'))+'\n').encode()

raw=gzip.decompress(INPUT.read_bytes())
assert sha(raw)==WORD_SHA and sha(BOOK.read_bytes())==BOOK_SHA
ALL=[list(map(int,line.split())) for line in raw.splitlines()]
review=json.loads(BOOK.read_bytes())
NEW=review['all_new_ids'];IDS=review['A_parity_ids_among_new']
assert len(ALL)==5439 and len(NEW)==len(set(NEW))==714 and sorted(NEW)==NEW
assert IDS==[i for i in NEW if sum(sum(e%8==a for e in ALL[i])%2 for a in range(8)) in (1,7)]
assert len(IDS)==len(set(IDS))==148
physical.readrow=lambda i:ALL[i]

def formula(idx):
    T=set(ALL[idx])
    c,geom=physical.make(idx,None,spins=False,roots_mode='empties')
    used={abs(l)-1 for cl in c.cl for l in cl if 1<=abs(l)<c.one}
    assert used<=set(physical.edges) and len(used)==geom['physical_edges']
    extra=[f for f in physical.faces if used.issuperset(f) and not T.intersection(f)]
    first=len(c.cl)
    for f in extra:
        for mask in range(16):
            if mask.bit_count()%2==0:
                c.cl.append([-(e+1) if mask>>p&1 else e+1 for p,e in enumerate(f)])
    serial=(f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,cl))+' 0\n' for cl in c.cl)).encode()
    meta=dict(row=idx,support=ALL[idx],variables=c.n,clauses=len(c.cl),cnf_sha256=sha(serial),
              base_geometry=geom,added_odd_faces=len(extra))
    assert first+8*len(extra)==len(c.cl)
    return c,meta,serial
