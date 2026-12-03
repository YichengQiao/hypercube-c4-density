"""Recover actual edge pairs and find explicit disjoint charges for coarse misses."""
import gzip,json,random,sys
from pathlib import Path
D=Path(__file__).resolve().parent
def physical(g,odd=False):
    e=set()
    for d,z in enumerate(g):
        for a in range(64):
            if a.bit_count()%2!=1:continue
            b=(a&31)if odd else (a&((1<<d)-1)) | ((a>>(d+1))<<d)
            if z>>b&1:e.add((a,a^(1<<d)))
    return e
def match(g,rng):
    n=[[]for _ in range(64)]
    for a,b in sorted(g):n[a].append(b)
    order=list(range(64))
    if rng:
        rng.shuffle(order)
        for h in n:rng.shuffle(h)
    p={}
    def use(a,seen):
        for b in n[a]:
            if b in seen:continue
            seen.add(b)
            if b not in p or use(p[b],seen):
                p[b]=a;return True
        return False
    for a in order:use(a,set())
    return sorted((a,b)for b,a in p.items())
def ends(m):return set(z for e in m for z in e)
def solve(row,pair):
    H={x for x in range(64)if not(row[0]>>x&1)}
    assert sum(1<<((x&31)+(32 if x.bit_count()%2==0 else 0))for x in H)==pair[0]
    a,b=(physical(pair[s:s+6],True)for s in [1,7])
    i,j=physical(row[1:7])&a,physical(row[7:13])&b
    rng=random.Random(74)
    for t in range(128):
        x,y=match(i,rng),match(j,rng)
        W=H-ends(x)-ends(y)
        m=match({(z,w)for z,w in a&b if z not in W and w not in W},None)
        if len(x)+len(y)+len(m)+len(W)>70:
            return [x,y,m,sorted(W)]
    return None
def main(w,name,rec):
    data=json.load(gzip.open(D/(name+'.json.gz')))['checked']['rows']
    records=[];failed=[]
    for k,r in data.items():
        targets={j:i for i,j,_ in r['left']}
        stem=name+'-'+k
        inp={j:list(map(int,s.split()))for j,s in enumerate((w/(stem+'.in')).open(),-1)if j in targets}
        lines=iter((w/(stem+'.txt')).read_text().splitlines())
        for s in lines:
            if not s.startswith('OPEN '):continue
            pair=list(map(int,s.split()[1:]))
            flag,h=next(lines).split();assert flag=='ROW';h=int(h)
            code=solve(inp[h],pair)
            records.append([targets[h],inp[h],pair,code])
            if code is None:failed.append(targets[h])
    assert len(records)==sum(r['stats'][-1]for r in data.values())
    s=sorted(records)
    dst=D/(name+'-tails.json.gz')
    raw=json.dumps(s,separators=(',',':')).encode()
    if rec:dst.write_bytes(gzip.compress(raw,mtime=0))
    assert gzip.decompress(dst.read_bytes())==raw
    print(len(records),'remaining',failed[:40],len(failed))
if __name__=='__main__':main(Path(sys.argv[1]),sys.argv[2],'--record'in sys.argv)
