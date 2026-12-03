"""Check physical-layer isometry invariants against the stage 56/57 combined pool."""
from physical import *
from hashlib import sha256
import gzip, json, sys, time

def word(g):
    v=bytearray(128)
    for x,y in g:v[x]|=x^y;v[y]|=x^y
    return bytes(v)

def invariant(w):
    degree=[v.bit_count() for v in w];rows=[]
    for d in range(7):
        a,b=sorted(tuple(sorted(degree[x] for x in range(128) if (x>>d&1)==s)) for s in (0,1))
        rows.append((sum(bool(v&(1<<d)) for v in w)//2,a,b))
    return tuple(sorted(rows))

def prior():
    root=P.parents[1];repo=root.parent
    public=repo if (repo/'tools/seed-recipes.json').is_file() else repo/'public-release'
    names=['jsp-000102/phase60/tournament/representatives.txt.gz','jsp-000102/phase64/layers/stage54-edits.json',
           'jsp-000102/phase57/layers/facet-0.json','jsp-000102/phase57/layers/facet-1.json',
           'tools/seed-recipes.json','verification/q8_odd_square_682.json']
    inputs={n:((repo if n.startswith('jsp-000102/') else public)/n).read_bytes() for n in names}
    hashes={n:sha256(v).hexdigest() for n,v in inputs.items()}
    representatives=[bytes.fromhex(l.split()[0].decode()) for l in gzip.decompress(inputs[names[0]]).splitlines()]
    extra=json.loads(inputs[names[1]])['rows']
    assert len(representatives)==8254 and len(extra)==360
    recipes=json.loads(inputs[names[4]]);edges=json.loads(inputs[names[5]])['edges']
    assert len(recipes)==894 and len(edges)==682 and len(set(map(tuple,edges)))==682
    ref=bytearray(256)
    for x,y in edges:
        assert 0<=x<y<256 and (x^y).bit_count()==1
        ref[x]|=x^y;ref[y]|=x^y
    parents={}
    for k in sorted({a for a,b,c in extra}):
        tag,spin,edits=recipes[k];assert tag=='switch'
        bits=int(spin,16);g=bytearray(ref)
        for x in range(256):
            for d in range(8):
                y=x^(1<<d)
                if x<y and ((bits>>x)^(bits>>y))&1:g[x]^=1<<d;g[y]^=1<<d
        for c in edits:
            x,d=divmod(c,8);assert 0<=x<256 and not x>>d&1
            g[x]^=1<<d;g[x^(1<<d)]^=1<<d
        assert sum(v.bit_count() for v in g)==2*682
        parents[k]=bytes(g)
    assert len(parents)==188
    # The tagged bytes and facet bytes were compared against the historical seedbook path.
    assert sha256(b''.join(k.to_bytes(2,'little')+v for k,v in parents.items())).hexdigest()=='44274a8e2ce4ad38384d10d43e5e9846e72badee01161e1f3165ede1b27e8030'
    for k,ds,_ in extra:
        g=bytearray(parents[k])
        for c in ds:
            x,d=divmod(c,8);g[x]^=1<<d;g[x^1<<d]^=1<<d
        for d in range(8):
            low=(1<<d)-1
            for b in (0,1):representatives.append(bytes((v&low)|((v>>(d+1))<<d) for x,v in enumerate(g) if (x>>d&1)==b))
    assert sha256(b''.join(representatives[8254:])).hexdigest()=='3c574ba355ae2c818e42a010a8135a0726031aa868de47d674f986cc27ae7485'
    for g,n in zip(shores(read('control.edges'),7),names[2:4]):
        for add,rm in json.loads(inputs[n]):
            def decode(c):return (c//8,c//8^(1<<(c%8)))
            a,r=set(map(decode,add)),set(map(decode,rm));assert r<=g and not g&a
            representatives.append(word((g-r)|a))
    assert sha256(b''.join(representatives)).hexdigest()=='1deb6a0cb3444e875f8d5e97c6dd74514eb8803b675f29e594916a3b67c5675f'
    return representatives,hashes

def main():
    c=time.process_time();data=json.loads((P/'results.json').read_bytes())['checked'];targets={}
    from replay import winner
    for q in data['phases']:
        for r in q['winners']:
            key=f"{q['seed']}-{q['axis']}-{r['left_edges']}-{r['changed_edges']}"
            g,_=winner(q['seed'],q['axis'],q['kind'],r);targets[key]=[invariant(word(s)) for s in shores(g,7)]
    wanted={v for row in targets.values() for v in row};hits=Counter();reps,hashes=prior()
    signatures={tuple(sorted(t[0] for t in v)) for v in wanted}
    for w in reps:
        if tuple(sorted(sum(x>>d&1 for x in w)//2 for d in range(7))) in signatures:
            hits[invariant(w)]+=1
    out=dict(files=hashes,entries=len(reps),hits={k:[hits[s] for s in a] for k,a in targets.items()})
    f=P/'gallery.json'
    if '--record' in sys.argv:f.write_text(json.dumps(dict(checked=out,cpu_seconds=round(time.process_time()-c,3)),indent=1)+'\n')
    else:assert out==json.loads(f.read_bytes())['checked']
    print(out['hits'])
if __name__=='__main__':main()
