"""Compare against the specific earlier physical libraries without redistributing their raw caches."""
from pathlib import Path
import gzip,hashlib,json,time,resource
from collections import Counter
P=Path(__file__).resolve().parent;J=P.parents[1]

def tests(w):
    assert len(w)==128
    deg=[b.bit_count() for b in w]
    size=sum(deg)//2
    if size not in (298,299,300):return []
    s=[sum((v>>i)&1 for v in w)//2 for i in range(7)]
    heavy=[i for i,t in enumerate(s) if t==1539-5*size]
    if len(heavy)!=1:return []
    h,=heavy
    target=sorted([size-257]*3+[size-256]*3)
    if sorted(s[i] for i in range(7) if i!=h)!=target:return []
    rows=[]
    for i in range(7):
        if i==h:continue
        lo=(sum(t for x,t in enumerate(deg) if not x&(1<<i))-s[i])//2
        rows.append(sorted([lo,size-s[i]-lo]))
    return [h] if sorted(rows)==[[128,128]]*3+[[128,129]]*3 else []

def run(record):
    bank=J/'phase60/tournament/representatives.txt.gz'
    old=gzip.decompress(bank.read_bytes()).splitlines()
    base=J/'phase51/anchor-audit/seedbook.gz';sds=gzip.decompress(base.read_bytes())
    mod=J/'phase54/construct/new.json';edits=json.loads(mod.read_bytes())['rows']
    a=[];b=[];c=[]
    for i,l in enumerate(old):
        w=bytes.fromhex(l.split()[0].decode())
        if tests(w):a.append(i)
    for j,(k,delta,_) in enumerate(edits):
        g=bytearray(sds[k*256:k*256+256])
        for e in delta:
            v,d=divmod(e,8);g[v]^=1<<d;g[v^(1<<d)]^=1<<d
        for i in range(8):
            m=(1<<i)-1
            for side in (0,1):
                w=bytes((u&m)|((u>>(i+1))<<i) for x,u in enumerate(g) if x>>i&1==side)
                if tests(w):b.append([j,i,side])
    src=J/'phase59/construction/source'
    oldg=[tuple(map(int,l.split())) for l in (src/'one-square.edges').read_bytes().splitlines()]
    for s in range(2):
        G={(x%128,y%128) for x,y in oldg if x//128==y//128==s}
        for k,(add,rem) in enumerate(json.loads((src/f'facet-{s}.json').read_bytes())):
            g=set(G)
            for e in rem:
                x,d=divmod(e,8);g.remove((x,x^(1<<d)))
            for e in add:
                x,d=divmod(e,8);g.add((x,x^(1<<d)))
            w=bytearray(128)
            for x,y in g:w[x]|=x^y;w[y]|=x^y
            if tests(w):c.append([s,k])
    result=dict(sha256={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in [bank,base,mod,*sorted(src.iterdir())]},
                tested=[len(old),len(edits)*16,133],passing=[a,b,c])
    print(result['tested'],list(map(len,result['passing'])),time.process_time(),flush=True)
    dest=P/'library.json'
    if record:dest.write_text(json.dumps(dict(checked=result,cpu=time.process_time(),peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==result
if __name__=='__main__':
    import sys
    run('--record' in sys.argv)
