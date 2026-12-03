"""Count both signs of every weight-two character on all surviving rank-two hole orbits."""
import argparse,collections,gzip,hashlib,itertools,json,time
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def main():
    a=argparse.ArgumentParser();a.add_argument('--record',action='store_true');args=a.parse_args()
    t=time.process_time()
    paths=[J/'phase64/census/remaining.json.gz',J/'phase63/rank2/count.json',J/'phase66/characters/front.json']
    rows=json.loads(gzip.decompress(paths[0].read_bytes()));groups=json.loads(paths[1].read_bytes())['checked']['classes']
    old={(g,m) for g,m,*_ in json.loads(paths[2].read_bytes())['checked']['rows']}
    sides=[sum(1<<x for x in range(128) if (x>>i^x>>j)&1) for i,j in itertools.combinations(range(7),2)]
    hist=collections.defaultdict(lambda:[0,0]);bad=[]
    for group,st,n in rows:
        word=int(st,16) if isinstance(st,str) else st
        if (group,word) in old:continue
        gs=groups[group]['space'];rs=sorted({min(x^y for y in gs) for x in range(128)})
        holes=sum(1<<(r^y) for i,r in enumerate(rs) if word>>i&1 for y in gs)
        assert holes.bit_count()==40
        vals=[(holes&s).bit_count() for s in sides]
        margin=min(min(k,40-k) for k in vals);mult=n*groups[group]['spaces']
        hist[margin][0]+=1;hist[margin][1]+=mult
        if margin<9:bad.append([group,word,mult,margin])
    assert sum(c[0] for c in hist.values())==3034
    data=dict(distribution=sorted([n,*v] for n,v in hist.items()),removed=bad,
              hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in paths})
    path=D/'periods.json'
    if args.record:path.write_text(json.dumps(dict(checked=data,cpu_s=time.process_time()-t),indent=1)+'\n')
    else:assert json.loads(path.read_bytes())['checked']==data
    print('margin/orbits/labelled',data['distribution'],'removed',len(bad))
if __name__=='__main__':main()
