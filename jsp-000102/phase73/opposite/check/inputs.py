"""Check mixed inputs independently in the physical coordinate frame."""
from pathlib import Path
import gzip,hashlib,itertools,json,math,struct,sys,collections,functools,time
D=Path(__file__).resolve().parent;P=D.parents[1];J=P.parent
def sha(x):return hashlib.sha256(x).hexdigest()
def digest(p):return sha(p.read_bytes())
def load(p):return json.loads(gzip.decompress(p.read_bytes())if p.suffix=='.gz'else p.read_bytes())
@functools.lru_cache(None)
def act(p):
    def push(x):return sum(1<<k for k,t in enumerate(p)if x>>t&1)
    hi=[push(x)for x in range(64)]; m=[hi]
    for k,t in enumerate(p):
        z=[]
        for v in range(32):
            lo=v%(1<<t);u=push(2*v-lo);z.append((u+u%(1<<k))//2)
        m.append(z)
    return m
def rename(word,t):
    z=0
    while word:
        v=word&-word;z|=1<<t[v.bit_length()-1];word-=v
    return z
def near(r):
    q=r[13:]
    p=tuple(i for v in sorted(set(q[:5])) for i in range(5) if q[i]==v)+(5,)
    m=act(p)
    return [rename(r[0],m[0])]+[rename(r[u+t],m[k+1])for u in (1,7)for k,t in enumerate(p)]+[q[t]for t in p]
def check(d,cover,record):
    t=time.process_time()
    index=load(P/'min37/index.json.gz')['checked']
    assert digest(cover)==index['cover']
    keep={int(s[2:])for s in index['rows']if s.startswith('R ')}
    a=collections.defaultdict(list)
    for i,s in enumerate(cover.open()):
        if i in keep:
            r=near(list(map(int,s.split())));a[tuple(85-z for z in r[13:])].append(r)
    assert sum(map(len,a.values()))==19867 and len(a)==3
    raw=(d/'130b').read_bytes();mass=collections.Counter();pos=0
    for i in range(18,22):
        size=32*load(P/'min37/prisms.json.gz')['data'][str(i)][1]
        z=raw[pos:pos+size];pos+=size
        assert sha(z)==load(P/'min37/prisms.json.gz')['data'][str(i)][0]
        for r in struct.iter_unpack('<8I',z):
            s=tuple(sorted(v.bit_count()for v in r[:6]))
            assert sum(s)==130 and min(s)==i
            mass[s]+=r[6]
    assert pos==len(raw) and sum(mass.values())==60176851200
    high=load(J/'phase64/census/atlas132.json.gz')['graphs']
    def rows(p):return [list(map(int,s.split()))for s in p.read_text().splitlines()]
    assert rows(d/'132')==[r[:7]for r in high]
    hs=set()
    for r in high:hs.update(itertools.permutations(v.bit_count()for v in r[:6]))
    cases=[]
    for i,(req,words)in enumerate(sorted(a.items(),key=lambda x:len(x[1]))):
        assert rows(d/str(i))==[list(req)]+words
        arms=[]
        for h in hs:
            l=tuple(sorted(req[j]-h[j]for j in range(6)))
            if l not in mass:continue
            mult=math.prod(math.factorial(l.count(v))for v in set(l))
            assert mass[l]*mult%720==0
            arms.append([mass[l]*mult//720,*h,*l])
        assert rows(d/('s'+str(i)))==sorted(arms)
        cases.append([len(words),len(arms)])
    ck=dict(hash={s:digest(d/s)for s in ['132','130b','0','1','2','s0','s1','s2']},cases=cases)
    path=D/'inputs.json';x=dict(checked=ck,cpu_s=time.process_time()-t)
    if record:path.write_text(json.dumps(x,indent=2)+'\n')
    assert load(path)['checked']==ck
    print(x)
if __name__=='__main__':check(Path(sys.argv[1]),Path(sys.argv[2]),'--record'in sys.argv)
