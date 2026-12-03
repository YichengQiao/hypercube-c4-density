"""Independent occupancy enumeration and optional isolated Lean 4.19 compilation."""
import argparse, hashlib, itertools, json, os, re, shutil, subprocess, tempfile, time
from pathlib import Path

D = Path(__file__).resolve().parent
NAMES = ("FourCuts69.lean", "Five69.lean")
def cap(n):
    return min(32+4*n,40+n-n%2,48)

def inspect():
    src = (D/NAMES[0]).read_text(encoding='utf8')
    axes='ABCD'
    for label in ['sum16',*axes,*(a+b for a,b in itertools.combinations(axes,2))]:
        expr=src.split('def '+label+' (m : Cells) := ')[1].splitlines()[0]
        mask=0 if label=='sum16' else sum(1<<axes.index(c) for c in label)
        assert [int(x) for x in re.findall(r'm (\d+)',expr)]==[x for x in range(16) if x&mask==mask]
    for j,a in enumerate(axes):
        expr=src.split('def omit'+a+' (m : Cells) : Row :=\n')[1].splitlines()[0]
        entries=[int(x) for x in re.findall(r'm (\d+)',expr)]
        assert sorted(entries)==list(range(16))
        for n,x in enumerate(entries):
            assert x>>j&1==n%2 and x%(1<<j)+(x>>(j+1)<<j)==n//2
    # Choose the four heaviest occupancy cells AB, AC, BC, ABC independently.
    # Margins and the population determine the other four cells uniquely.
    triples=[]
    for ab,ac,bc,t in itertools.product(range(6), repeat=4):
        if not all(4<=v+t<=5 for v in (ab,ac,bc)): continue
        arr=[0,12-ab-ac-t,12-ab-bc-t,ab,12-ac-bc-t,ac,bc,t]
        arr[0]=40-sum(arr)
        if min(arr)<0 or max(arr)>16 or sum(map(cap,arr))<340: continue
        triples.append(arr)
    assert len(triples)==19 and min(a[0] for a in triples)==14
    # Enumerate every zero cell and its four single neighbors.
    low=40
    for z in range(9):
        for singles in itertools.product(range(9),repeat=4):
            if z+min(singles)>=14: low=min(low,z+sum(singles))
    assert low==32
    assert 5*18+11*12+3*(40-low)==246<255
    # In the separate five-axis problem, check weight frequencies directly.
    # We determine the frequencies of weights 2 and 3 from the two sums.
    best=0
    for z,a,e,f in itertools.product(range(5),range(21),range(16),range(5)):
        b=40-z-a-e-f
        c=60-a-4*e-5*f-2*b
        b-=c
        if min(b,c)>=0:
            best=max(best,b+3*c+6*e+10*f)
    assert best<40
    return dict(triples=triples,minimum_zero_and_singles=low,cap=246,five_axis_relaxation=best,
                sha256={n:hashlib.sha256((D/n).read_bytes()).hexdigest() for n in (*NAMES,'replay.py')})

def compile(lean):
    exe=shutil.which(lean) or str(Path(lean).resolve())
    version=subprocess.check_output([exe,'--version'],text=True).strip()
    assert 'version 4.19.0' in version
    wall=time.perf_counter();cpu=0;axioms=[]
    with tempfile.TemporaryDirectory() as tmp:
        env=dict(os.environ);env.pop('LEAN_PATH',None)
        for n in NAMES:
            name=Path(tmp)/n
            shutil.copyfile(D/n,name)
            if os.name!='nt':
                import resource
                before=resource.getrusage(resource.RUSAGE_CHILDREN)
            p=subprocess.Popen([exe,'-j','1','-DwarningAsError=true',str(name)],text=True,
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=tmp,env=env)
            lines=p.communicate()[0]
            assert p.returncode==0, lines
            if os.name=='nt':
                import ctypes
                t=[ctypes.c_uint64() for _ in range(4)]
                assert ctypes.windll.kernel32.GetProcessTimes(ctypes.c_void_p(int(p._handle)),
                                                                  *(ctypes.byref(x) for x in t))
                cpu+=(t[2].value+t[3].value)/1e7
            else:
                after=resource.getrusage(resource.RUSAGE_CHILDREN)
                cpu+=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime
            axioms.extend(lines.strip().splitlines())
    assert len(axioms)==4
    for line in axioms:
        assert set(line.split('[')[1].split(']')[0].split(', '))<={'propext','Quot.sound','Classical.choice'}
    return dict(version=version,cpu_s=round(cpu,3),wall_s=round(time.perf_counter()-wall,3),axioms=axioms)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean');p.add_argument('--record',action='store_true')
    a=p.parse_args()
    start=time.process_time()
    out=dict(checked=inspect(),python_s=round(time.process_time()-start,3))
    if a.lean:out['lean']=compile(a.lean)
    dest=D/'receipt.json'
    if a.record:
        assert a.lean
        dest.write_text(json.dumps(out,indent=2)+'\n')
    else:
        r=json.loads(dest.read_text())
        assert out['checked']==r['checked']
        if a.lean:assert out['lean']['axioms']==r['lean']['axioms']
    print('Four-cut capacity: 246 < 255. Five-cut pair bound:',out['checked']['five_axis_relaxation'])
    if a.lean:print(out['lean'])
if __name__=='__main__':main()
