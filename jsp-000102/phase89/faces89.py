"""Enumerate the vertices, actual edges and squares on every saved far face."""
import sys,re,json,itertools,hashlib
import roots89
D=roots89.D
def physical(v):
    edges=set()
    for a in range(7):
        for i in range(64):
            if v>>(64*a+i)&1:
                low=i%(1<<a)+((i>>a)<<(a+1))
                edges.add((low,low+(1<<a)))
    assert len(edges)==301 and not v>>448
    assert all(0<=u<w<128 and (u^w).bit_count()==1 for u,w in edges)
    hist=[0]*5
    for i,j in itertools.combinations(range(7),2):
        for x in range(128):
            a=1<<i;b=1<<j
            if x&(a|b):continue
            hist[sum(y in edges for y in ((x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)))]+=1
    assert sum(hist)==672 and hist[-1]==0
    return hist
def audit():
    if not __debug__:raise RuntimeError
    source=roots89.data()
    assert (D/'Roots89.lean').read_bytes()==source
    groups={}
    for k,t in re.findall(r'def far(\d):List Nat:=\[([^\]]+)\]',source.decode()):
        masks=list(map(int,t.split(',')))
        counts=list(map(physical,masks))
        groups[k]=dict(faces=len(masks),square_histogram=list(map(sum,zip(*counts))),source=hashlib.sha256(source).hexdigest())
    assert sorted(v['faces']for v in groups.values())==[91,161]
    f=D/'faces.json'
    if '--record'in sys.argv:f.write_text(json.dumps(groups,indent=1)+'\n')
    else:assert groups==json.loads(f.read_text())
    print(groups)
if __name__=='__main__':audit()
