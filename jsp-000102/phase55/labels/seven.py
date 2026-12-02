from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse, json, time, resource
HERE = Path(__file__).resolve().parent
CAT = HERE.parents[1] / 'phase45/high/catalog.json'
BASE = 69853532380292814
DEN = 1680 * 2**46

def counts(mask, n=7):
    edges = [(v, v ^ (1 << i)) for i in range(n) for v in range(1 << n) if not v >> i & 1]
    chosen = {p for k, p in enumerate(edges) if mask >> k & 1}
    assert mask >> len(edges) == 0
    different = triples = 0
    for i,j in combinations(range(n),2):
        labels = {}
        for x in range(1<<n):
            if x & ((1<<i)|(1<<j)): continue
            a,b,c = x ^ 1<<i, x ^ 1<<j, x ^ 1<<i ^ 1<<j
            missing = [axis for edge,axis in [((x,a),i),((b,c),i),((x,b),j),((a,c),j)] if edge not in chosen]
            assert missing
            if len(missing)==1: labels[x]=missing[0]; triples+=1
        for x,y in combinations(labels,2):
            different += (x ^ y).bit_count()==2 and labels[x]!=labels[y]
    return triples,different

def main():
    raw=CAT.read_bytes(); rows=[]
    for word,excess,*_ in json.loads(raw):
        a,b=counts(int(word,16)); assert b>0 and excess>0
        rows.append([a,b,excess])
    assert len(rows)==192
    lam=max(F(e*3360,b*DEN) for _,b,e in rows)
    win=[i for i,(_,b,e) in enumerate(rows) if F(e*3360,b*DEN)==lam]
    return dict(catalog_sha256=sha256(raw).hexdigest(),orbits=len(rows),
                triples_range=[min(a for a,b,e in rows),max(a for a,b,e in rows)],
                conflict_range=[min(b for a,b,e in rows),max(b for a,b,e in rows)],
                base=str(F(BASE,DEN)),slope=str(lam),winners=win,rows=rows)

if __name__=='__main__':
    parser=argparse.ArgumentParser(); parser.add_argument('--save',action='store_true'); opts=parser.parse_args()
    t=time.process_time(); result=main(); path=HERE/'seven.json'
    if opts.save: path.write_text(json.dumps(result,indent=1)+'\n')
    assert result==json.loads(path.read_bytes())
    print({k:v for k,v in result.items() if k!='rows'})
    print(float(F(result['base'])),float(F(result['slope'])),time.process_time()-t,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

