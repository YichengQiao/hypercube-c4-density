"""Stage independently replayable LRAT and Lean modules for a single family."""
import argparse,hashlib,json,subprocess,sys,tarfile,tempfile,resource,time
from pathlib import Path

D=Path(__file__).resolve().parent
J=D.parent

def aggregate(w,name,modules):
    lines=['import '+m for m in modules]
    lines+=['namespace '+name,'open Holes68','set_option maxRecDepth 16000',
            'set_option maxHeartbeats 5000000',
            'def cases : List Board := '+' ++ '.join(m+'.boards'for m in modules),
            'theorem allOK : cases.all checked = true := by',
            '  simp only [cases,List.all_append,Bool.and_true,'+','.join(m+'.valid'for m in modules)+']',
            'theorem impossible (p : Board) (h : p ∈ cases) (v : Nat → Bool) : ¬ Sat v p.full :=',
            '  fullUnsat p (List.all_eq_true.mp allOK p h) v',
            '#print axioms impossible','end '+name]
    (w/(name+'.lean')).write_text('\n'.join(lines)+'\n')

def sources(which,w,t):
    if which=='adj':
        subprocess.run([sys.executable,'-B',J/'phase70/adj/lean.py','--emit',w],check=True)
        return
    if which=='group':
        subprocess.run([sys.executable,'-B',D/'column/core.py','0','1055','--export',w],check=True)
        return
    w.mkdir()
    sys.path.insert(0,str(D/which))
    if which=='five':
        from lean import generate
        modules,_=generate(w,range(1568),16)
        aggregate(w,'FiveCase71',modules[1:])
        return
    subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',t/'c'],capture_output=True,check=True)
    if which=='four':
        from lean import generate
        modules=[]
        for i in range(0,2786,16):
            m,_=generate(w,t,list(range(i,min(i+16,2786))))
            modules.append(m)
        aggregate(w,'FourCase71',modules)
        return
    from projection import generate
    aggregate(w,'EndCase71',generate(w,t))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('which',choices=['adj','group','four','five','j42'])
    p.add_argument('output',type=Path)
    a=p.parse_args()
    start=time.monotonic()
    with tempfile.TemporaryDirectory()as t:
        work=Path(t)/'proofs'
        sources(a.which,work,Path(t))
        seal=hashlib.sha256()
        size=number=0
        with tarfile.open(a.output,'x',format=tarfile.USTAR_FORMAT) as tar:
            for path in sorted(work.iterdir()):
                if path.name=='modules.txt':continue
                assert path.suffix in ('.lean','.txt','.lrat','.ids')
                sha=hashlib.sha256(path.read_bytes()).hexdigest()
                seal.update(f'{sha} {path.name}\n'.encode())
                meta=tarfile.TarInfo(path.name)
                meta.size=path.stat().st_size
                with path.open('rb')as f:tar.addfile(meta,f)
                number+=1
                size+=meta.size
        r=resource.getrusage(resource.RUSAGE_CHILDREN)
        secs=time.process_time()+r.ru_utime+r.ru_stime
        result=dict(inputs=seal.hexdigest(),files=number,bytes=size,cpu_s=round(secs,3),
                    wall_s=round(time.monotonic()-start,3))
        a.output.with_suffix('.json').write_text(json.dumps(result,indent=1)+'\n')
        print(a.which,result,flush=True)

if __name__=='__main__':
    main()
