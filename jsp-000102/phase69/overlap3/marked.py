"""Check the original catalogue with every possible distinguished direction."""
import gzip, json, hashlib, sys, time
from collections import Counter
from pathlib import Path

D=Path(__file__).resolve().parent
bank=D.parents[1]/'phase64/census/atlas132.json.gz'
def load(f):return json.loads(gzip.decompress(f.read_bytes()))
def sha(x):return hashlib.sha256(x).hexdigest()
def check(edges,n):
    E=set(tuple(e) for e in edges)
    assert len(E)==len(edges)
    assert all(0<=x<y<1<<n and (x^y).bit_count()==1 for x,y in E)
    stats=Counter()
    for x in range(1<<n):
        for y in range(x+1,1<<n):
            if x&y!=x or (x^y).bit_count()!=2:continue
            t=(x^y)&-(x^y)
            stats[sum(a in E for a in [(x,x+t),(x,y-t),(x+t,y),(y-t,y)])]+=1
    assert sum(stats.values())==n*(n-1)*(1<<(n-3)) and not stats[4]
    return [stats[i] for i in range(5)]
def main(record):
    start=time.process_time()
    raw=[g[:6] for g in load(bank)['graphs']]
    assert len(raw)==122
    sel=load(D/'cross-40-129-5000-special.json.gz')['checked']['cases'][-1]
    chosen=sel['atlas_id'],sel['axis']
    weak=[]; witness=None
    for a,g in enumerate(raw):
        E=set()
        for i,w in enumerate(g):
            assert 0<=w<2**32
            for z in range(32):
                if w>>z&1:
                    x=z+(z>>i<<i)
                    E.add((x,x+2**i))
        assert len(E)==132
        check(E,6)
        for j in range(6):
            if g[j].bit_count()!=23:continue
            strong=set()
            for x,y in E:
                if ((x|y)>>j)&1 or (x+2**j,y+2**j) not in E:continue
                strong.update((x,y))
            missing=[x for x in range(64) if not (x>>j)&1 and x not in strong]
            assert len(missing)<=1
            weak.append([a,j,missing])
            if (a,j)==chosen:
                def conv(x):return 64+(x^(32+2**j) if (x>>j^x>>5)&1 else x)
                witness=sorted([tuple(sorted((conv(x),conv(y)))) for x,y in E]+
                    [tuple(p) for p in sel['evidence']['low']]+
                    [(x,x+64) for x in sel['evidence']['crossings']])
    assert Counter(len(l) for _,_,l in weak)=={0:99,1:30}
    squares=check(witness,7)
    directions=[sum(y-x==1<<i for x,y in witness) for i in range(7)]
    assert directions==sel['counts'] and len(witness)==296
    data=dict(input_sha=sha(bank.read_bytes()),weak=weak,control=list(chosen),
              squares=squares,directions=directions)
    for name,rows in [('marked.txt',raw),('witness.edges',witness)]:
        src=''.join(' '.join(map(str,r))+'\n' for r in rows).encode()
        data[name]=sha(src)
        if record:(D/name).write_bytes(src)
        else:assert src==(D/name).read_bytes()
    sec=round(time.process_time()-start,4)
    if record:(D/'marked.json').write_text(json.dumps(dict(checked=data,cpu_s=sec),indent=2)+'\n')
    else:assert data==json.loads((D/'marked.json').read_bytes())['checked']
    print('122 roots; 129 marks (99 strong everywhere, 30 with one exception);',directions,squares,sec)
if __name__=='__main__':main('--record' in sys.argv)
