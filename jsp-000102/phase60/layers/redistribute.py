"""Move each of the five depicted common deletions between its two copies."""
from pathlib import Path
import hashlib,json,sys,time
from cube import hist,local_facet
P=Path(__file__).resolve().parent

def main(record):
    base=json.loads((P/'scan.json').read_bytes())['checked']
    best=json.loads((P/'trim.json').read_bytes())['checked']['tested'][-1]
    # All five removals in the displayed chart are common edges. The same C works.
    m=base['bits']
    H={(x,x+(1<<i)) for i in range(7) for x in range(128) if not x&(1<<i) and
       (int(m[x])+int(m[x+(1<<i)])+(x%(1<<i)).bit_count())%2}
    K=local_facet(*best['partner'])
    p=best['axis_map'];t=best['translation']
    T=[t^sum((1<<p[i]) for i in range(7) if x&(1<<i)) for x in range(128)]
    low={tuple(sorted((T[x],T[y]))) for x,y in K}
    removed=list(map(tuple,best['common_removed']))
    assert len(set(removed))==len(removed)==5 and set(removed)<=H&low
    seed={tuple(map(int,l.split())) for l in (P/'300-298.edges').read_bytes().splitlines()}
    V={(x,y) for x,y in seed if x^y==128}
    assert len(V)==76
    digest=[]
    for mask in range(32):
        L=H-{e for i,e in enumerate(removed) if mask>>i&1}
        U=low-{e for i,e in enumerate(removed) if not mask>>i&1}
        G=L|{(x+128,y+128) for x,y in U}|V
        s=[sum(x^y==1<<i for x,y in G) for i in range(8)]
        q=hist(G)
        assert s==[85,85,85,85,85,88,85,76] and q[-1]==0 and sum(q)==1792
        blob=''.join(f'{a} {b}\n' for a,b in sorted(G)).encode()
        digest.append([mask,len(L),len(U),hashlib.sha256(blob).hexdigest(),q])
    out={'removed':removed,'connector_word_from':'300-298.edges','graphs':digest}
    out=json.loads(json.dumps(out))
    f=P/'redistributed.json'
    if record:f.write_text(json.dumps(dict(checked=out,cpu=time.process_time()),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==out
    print(32,sorted({tuple(r[1:3]) for r in digest}),round(time.process_time(),3))
if __name__=='__main__':main('--record' in sys.argv)
