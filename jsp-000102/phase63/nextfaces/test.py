"""Bounded batch of fully priced physical Q5 questions using dense square-free layers."""
from pathlib import Path
from itertools import permutations,combinations
from functools import cache
from collections import Counter
from catalogue import locked,DIGEST
import gzip,hashlib,json,resource,subprocess,tempfile,time,sys
P=Path(__file__).resolve().parent
E=[(x+s,(x|1<<d)+s) for s in (0,16) for d in range(4) for x in range(16) if not x>>d&1]+[(x,x+16) for x in range(16)]
F=[sum(1<<E.index(e) for e in [(x,x+i),(x,x+j),(x+i,x+i+j),(x+j,x+i+j)])
   for i,j in combinations([1,2,4,8,16],2) for x in range(32) if not x&(i|j)]
def physical(A,B,m,k):
    assert (A|B)<1<<80 and A.bit_count()+B.bit_count()>=k
    assert not any(A&s==s or B&s==s for s in F)
    assert not any((A&B)>>i&1 and not ((m>>x|m>>y)&1) for i,(x,y) in enumerate(E))
@cache
def orbit(m):
    pts=[x for x in range(32) if m>>x&1];out=set()
    for p in permutations(range(5)):
        vs=[sum(((x>>j)&1)<<d for j,d in enumerate(p)) for x in pts]
        for t in range(32):out.add(sum(1<<(v^t) for v in vs))
    assert min(out)==m
    return sorted(out)
def anchors(k):
    rows=locked()
    assert Counter(n for n,w,size in rows)=={55:546,56:11}
    standard=[(x,x|1<<d) for d in range(5) for x in range(32) if not x>>d&1]
    full=[]
    for n,w,size in sorted(rows,reverse=True):
        if 2*n<k:continue
        A=sum(1<<E.index(e) for i,e in enumerate(standard) if w>>i&1)
        assert A.bit_count()==n and all(A&s!=s for s in F)
        full.append(f'{A&0xffffffff} {A>>32&0xffffffff} {A>>64}')
    return full
def queries():
    rows=json.loads(gzip.decompress((P/'ranked.json.gz').read_bytes()))
    out=[];used=set()
    for target,limit in ((107,54),):
        taken=0
        for m,k,benef,*rest in rows:
            if k!=target or m in used or m.bit_count()!=10:continue
            out.append((m,109,benef));used.add(m);taken+=1
            if taken>=limit:break
    return out
def run(record):
    start=time.monotonic();cpu=time.process_time();rows=[];source=P.parent/'transfer/dense5.cpp'
    with tempfile.TemporaryDirectory() as t:
        exe=Path(t)/'price';subprocess.run(['g++','-std=c++20','-O3','-mpopcnt',source,'-o',exe],check=True)
        for m,k,benef in queries():
            xs=orbit(m);aa=anchors(k)
            raw=(' '.join(map(str,[k,len(xs),0,*xs]))+'\n'+'\n'.join(aa)+'\n').encode()
            try:out=subprocess.check_output([exe],input=raw,timeout=1.0 if record else 15.0).decode().split()
            except subprocess.TimeoutExpired:
                rows.append([m,k,benef,len(xs),'UNKNOWN']);continue
            ans=out[0];v=list(map(int,out[1:]))
            if ans=='NONE':assert v[0]==len(aa) and v[1]==len(xs)*len(aa)
            else:
                assert ans=='YES';z,a,b,c,d,e,f,*stats=v
                assert z in xs;physical(a|(b<<32)|(c<<64),d|(e<<32)|(f<<64),z,k)
            rows.append([m,k,benef,len(xs),ans,*v])
    data=dict(queries=len(rows),outcomes=sorted([k,dict(Counter(r[4] for r in rows if r[1]==k))] for k in {r[1] for r in rows}),
              source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
              catalogue_sha256=DIGEST,rows=rows)
    dest=P/'tested.json';u=resource.getrusage(resource.RUSAGE_CHILDREN)
    if record:dest.write_text(json.dumps(dict(checked=data,cpu=round(time.process_time()-cpu+u.ru_utime+u.ru_stime,3),
                  wall=round(time.monotonic()-start,3),peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)),indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==data
    print(data['outcomes'],round(time.monotonic()-start,3))
if __name__=='__main__':run('--record' in sys.argv)
