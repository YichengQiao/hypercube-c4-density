"""Replay the five-site exclusion and check all deterministic counts."""
from pathlib import Path
import tempfile,subprocess,resource,sys,time,hashlib,json
import distant as odd
D=Path(__file__).resolve().parents[2]/'phase79/lights'
def replay():
    start=time.process_time()
    from itertools import permutations
    from five import slot
    group=[(a,b,2,*p,6,7) for a,b in [(0,1),(1,0)] for p in permutations(range(3,6))]
    tables=[[slot(sum(1<<t[i] for i in range(8)if (e//8)>>i&1),t[e%8])for e in range(2048)]for t in group]
    data=list(odd.survivors())
    assert len(data)==7509
    rows=sorted({min(tuple(sorted(t[e]for e in z))for t in tables)for z in data})
    from collections import Counter
    from five import faces
    print('cores',len(rows),flush=True)
    full=[]
    for w in rows:
        fd={k for k,v in Counter(f for e in w for f in faces(e)).items()if v%2}
        for x in range(5,128):
            e=slot(x,7)
            if len(fd^set(faces(e)))>=53:
                full.append(sorted([*w,e]))
    rows=full
    print('extensions',len(rows),flush=True)
    source={}
    with tempfile.TemporaryDirectory()as t:
        for fn in ('altmarks','local'):
            f=D/f'{fn}.cpp'
            s=f.read_text(encoding='utf8')
            source[fn]=hashlib.sha256(s.encode()).hexdigest()
            if fn=='local':
                assert s.count('defects==53')==s.count('room<=10')==1
                s=s.replace('defects==53','defects>=41').replace('room<=10','room<=16')
            p=Path(t)/f'{fn}.cpp';p.write_text(s)
            subprocess.run(['g++','-std=c++20','-O3','-march=native',str(p),'-o',str(Path(t)/fn)],check=True)
        def run(f,opts,data):
            raw=''.join(' '.join(map(str,r))+'\n'for r in data).encode()
            out=subprocess.run([str(Path(t)/f),*opts],check=True,input=raw,capture_output=True)
            return [list(map(int,r.split()))for r in out.stdout.splitlines()]
        ar=run('altmarks',['1'],[[i,*s]for i,s in enumerate(rows)])
        assert [r[0]for r in ar]==list(range(len(rows)))
        assert all(len(r)-3==r[2]for r in ar)
        br=run('local',['1','20'],[[i,n,*rows[i],*q]for i,_,n,*q in ar if n])
        assert [(r[0],r[1])for r in br]==[(r[0],r[2])for r in ar if r[2]]
        assert all(len(r)==3 for r in br)
    stats=[len(rows),sum(r[1]for r in ar),sum(r[2]for r in ar),len(br),sum(r[2]for r in br)]
    assert stats==[97534,5474557,5075986,92769,11871227]
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    print(json.dumps(dict(source_normalized_sha=source,counts=stats,survivors=0,
        cpu_s=time.process_time()-start+child.ru_stime+child.ru_utime,
        peak_process_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, child.ru_maxrss)),indent=2))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    replay()
