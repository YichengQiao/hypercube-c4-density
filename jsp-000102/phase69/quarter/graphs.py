"""Construct all 33 sharp physical Q6 examples and check every original square."""
import argparse, gzip, hashlib, itertools, json, time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
SOURCES=[J/'phase68/cuts/prisms.json',J/'phase64/census/atlas132.json.gz']
TARGETS=[80,85,90,95,100,101,104,107,108,109,110,111]+[112]*21

def prism(record,mask):
    edges=[(x,y) for x in range(32) for y in range(x+1,32) if (x^y).bit_count()==1]
    out={(x+t,y+t) for t,w in zip((0,32),record['boards']) for i,(x,y) in enumerate(edges) if int(w,16)>>i&1}
    out.update((x,x+32) for x in range(32) if not mask>>x&1)
    return out

def atlas(g,axis):
    def swap(v):
        return v^((1<<axis)+32) if (v>>axis^v>>5)&1 else v
    out=set()
    for d,word in enumerate(g[:6]):
        for i,x in enumerate(x for x in range(64) if not x>>d&1):
            if word>>i&1:
                out.add(tuple(sorted((swap(x),swap(x^(1<<d))))))
    return out

def generate():
    book=json.loads(SOURCES[0].read_bytes())['checked']['attempts']
    seed='02408001-100';m=int(seed.split('-')[0],16)
    base=prism(book[seed],m)
    holes=[x for x in range(32) if m>>x&1]
    for k in range(5):
        g=set(base)
        for x in holes[k:]:
            g.add((x,x+32))
            for d in range(5):g.remove(tuple(sorted((x+32,(x+32)^(1<<d)))))
        yield g,dict(prism=seed,restored=holes[k:])
    for key in ('01188001-101','00182441-104'):
        yield prism(book[key],int(key.split('-')[0],16)),dict(prism=key)
    bank=json.loads(gzip.decompress(SOURCES[1].read_bytes()))['graphs']
    for k in range(7,13):
        ix,axis=next((ix,i) for ix,r in enumerate(bank) for i in range(6) if r[i].bit_count()==32-k)
        g=atlas(bank[ix],axis)
        yield g,dict(atlas_index=ix,original_axis=axis)
    vertical=sorted((x,y) for x,y in g if y-x==32)
    assert len(vertical)==20
    for k in range(13,33):
        yield g-set(vertical[:k-12]),dict(trim_from=12,removed=k-12)

def inspect(g,k):
    assert all(0<=x<y<64 and (x^y).bit_count()==1 for x,y in g)
    directions=[sum(x^y==1<<i for x,y in g) for i in range(6)]
    assert directions[5]==32-k and sum(directions[:5])==TARGETS[k]
    squares=[0]*5
    for x in range(64):
        for a,b in itertools.combinations((1,2,4,8,16,32),2):
            if not x&(a|b):
                squares[sum(e in g for e in ((x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)))]+=1
    assert sum(squares)==240 and not squares[4]
    return dict(k=k,edges=len(g),axes=directions,horizontal=sum(directions[:5]),squares=squares)

def run(record=False):
    start=time.process_time();blocks=[];rows=[]
    for k,(g,source) in enumerate(generate()):
        rows.append(dict(**inspect(g,k),origin=source))
        blocks.append(str(k)+'\n'+'\n'.join(f'{x} {y}' for x,y in sorted(g)))
    assert len(blocks)==33
    data=('\n\n'.join(blocks)+'\n').encode()
    edgefile=D/'graphs.edges';log=D/'graphs.json'
    if record:edgefile.write_bytes(data)
    assert edgefile.read_bytes()==data
    for k,block in enumerate(edgefile.read_text().strip().split('\n\n')):
        header,*actual=block.splitlines()
        edges=[tuple(map(int,s.split())) for s in actual]
        assert int(header)==k and len(edges)==len(set(edges))
        assert all(rows[k][name]==v for name,v in inspect(set(edges),k).items())
    digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    out=dict(table=TARGETS,cases=rows,sha256={p.name:digest(p) for p in [*SOURCES,edgefile]})
    cost=round(time.process_time()-start,4)
    if record:log.write_text(json.dumps(dict(checked=out,cpu_s=cost),indent=1)+'\n')
    else:assert json.loads(log.read_bytes())['checked']==out
    print(TARGETS, len(rows)*240, 'physical squares inspected', cost)

if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--record',action='store_true')
    run(args.parse_args().record)
