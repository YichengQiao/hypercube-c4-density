"""Replay distinguished-axis S=5 elimination and the five-light-pivot obstruction."""
from pendant import *
from double import forms,test
D=Path(__file__).resolve().parents[2]/"phase79"/"lights"
def replay(overlap=False):
    start=time.process_time()
    shapes=forms()
    assert len(shapes)==15 and not any(list(test(S))for S in shapes)
    from overlap import generate as common
    rows=list(common() if overlap else generate())
    assert len(rows)==(5904 if overlap else 6995)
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
    assert stats==([5904,167664,158008,5368,758708] if overlap else
                   [6995,536209,514713,6903,1777444])
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    print(json.dumps(dict(source_normalized_sha=source,shapes=len(shapes),counts=stats,survivors=0,
        cpu_s=time.process_time()-start+child.ru_stime+child.ru_utime,
        peak_process_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, child.ru_maxrss)),indent=2))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    import sys
    replay('--overlap' in sys.argv)
