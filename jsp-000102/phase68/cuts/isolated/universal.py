"""All four-hole extreme colourings modulo the actual hole stabilizer and layer exchange."""
import argparse,collections,itertools,json,subprocess,tempfile
from pathlib import Path
from scan import D,E,cpu,basis,witness

FULL=(1<<80)-1
HOLES={0,15,22,25}
DUP=sum(1<<i for i,(x,y) in enumerate(E) if x in HOLES or y in HOLES)
def labels():
    faces=[]
    for a,b in itertools.combinations((1,2,4,8,16),2):
        for x in range(32):
            if x&(a|b):continue
            faces.append(sum(1<<E.index(e) for e in [(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)]))
    assert DUP.bit_count()==20
    # Give every nonincident edge opposite colours across each two-free-edge face.
    blocks=[];free=FULL^DUP
    while free:
        high=free&-free;low=0
        while True:
            old=high,low
            for f in faces:
                g=f&~DUP
                if g.bit_count()!=2:continue
                if g&high:low|=g&~high
                if g&low:high|=g&~low
                assert not high&low
            if old==(high,low):break
        free^=high|low;blocks.append((high,low))
    assert len(blocks)==24
    result=[]
    def search(i,first,second):
        if i==len(blocks):
            result.append(first);return
        for a,b in (blocks[i],blocks[i][::-1]):
            x,y=first|a,second|b
            if any((f&x)==f or (f&y)==f for f in faces if f&(a|b)):continue
            search(i+1,x,y)
    search(0,DUP,DUP)
    assert len(result)==len(set(result))==11104
    return set(result)
def representative_orbits(words):
    moves=[]
    for p in itertools.permutations(range(5)):
        v=[sum(1<<p[i] for i in range(5) if x>>i&1) for x in range(32)]
        for shift in HOLES:
            if {v[x]^shift for x in HOLES}!=HOLES:continue
            idx=[E.index(tuple(sorted((v[x]^shift,v[y]^shift)))) for x,y in E];tab=[]
            for k in range(0,80,8):
                row=[0]
                for i in idx[k:k+8]:row.extend([z|1<<i for z in row])
                tab.append(row)
            moves.append(tab)
    assert len(moves)==32
    left=set(words);reps=[]
    while left:
        w=min(left);orbit=set()
        for m in moves:
            u=sum(t[(w>>(8*i))&255] for i,t in enumerate(m))
            orbit.update([u,DUP|(FULL^u)])
        assert orbit<=left;left-=orbit;reps.append((w,len(orbit)))
    return reps
def main(record):
    st=cpu();words=labels();reps=representative_orbits(words);far=basis()
    masks=[z for w,n in reps for z in (w,DUP|(FULL^w))]
    def halves(w):return f'{w%2**64} {w>>64}\n'
    data=f'{len(far)} {len(masks)}\n'+''.join(map(halves,far+masks))+str(sum(1<<x for x in HOLES))+'\n'
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'scan';subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'frontier.cpp','-o',exe],check=True)
        raw=subprocess.check_output([exe],input=data.encode()).splitlines()
    detail=[]
    for i,(w,n) in enumerate(reps):
        r=[]
        for t in range(2):
            fields=raw[2*i+t].split();assert fields[0]==b'row' and int(fields[1])==2*i+t
            mn=int(fields[2]);counts=list(map(int,fields[3:20]));winner=int(fields[20])
            assert sum(counts)==10160 and counts[mn]==len(fields)-20
            assert len(witness(masks[2*i+t]&far[winner])['matching'])==mn
            r.append([mn,hex(far[winner]),counts[mn]])
        detail.append([hex(w),n,r[0],r[1]])
    dist=collections.Counter()
    for w,n,a,b in detail:dist[a[0]+b[0]]+=n
    out=dict(coloured_labels=len(words),stabilizer=32,layer_swap=True,orbits=len(detail),matching_tests=len(masks)*len(far),
             min_sum=min(dist),label_distribution=sorted(dist.items()),orbits_and_minimizers=detail)
    out=json.loads(json.dumps(out));path=D/'universal.json'
    if record:path.write_text(json.dumps(dict(checked=out,cpu_seconds=round(cpu()-st,4)),separators=(',',':'))+'\n')
    else:assert json.loads(path.read_bytes())['checked']==out
    print('universal',len(words),len(reps),out['min_sum'],out['label_distribution'],round(cpu()-st,4),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');main(p.parse_args().record)
