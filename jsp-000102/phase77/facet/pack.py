"""Apply the phase-76 covering and packing method to the indicated streams."""
from pathlib import Path
import sys,subprocess,json,resource,time
F=Path(__file__).resolve().parent
sys.path.insert(0,str(F.parents[1]/'phase76/facet'))
import importlib.util
spec=importlib.util.spec_from_file_location('f76run',F.parents[1]/'phase76/facet/run.py')
parent=importlib.util.module_from_spec(spec)
if "--slow" in sys.argv:
    # The large final stream can need more than 225 seconds on a slower GPU.
    src=Path(spec.origin).read_text()
    assert src.count('timeout=225')==1
    exec(compile(src.replace('timeout=225','timeout=900'),spec.origin,'exec'),parent.__dict__)
else:spec.loader.exec_module(parent)
from prepare import sha,build
def check(d,gpu):
    t=parent.cpu();w=time.monotonic();r=[]
    if '--reuse' not in sys.argv:build(d)
    more='--forty'in sys.argv
    upper='--upper'in sys.argv
    data='upper' if upper else 'forty' if more else 'twins'
    which=[11,12] if upper else [8,9,10]if more else [6,7]
    if '--mixed'in sys.argv:data='split39';which=[13,14,15]
    if '--odd'in sys.argv:data='odd39';which=[16,17,18]
    for k,a in zip(which,json.loads((F/(data+'.json')).read_text())['checked'],strict=True):
        name=d/f'{k}.out';assert sha(name)==a['sha']
        path=d/f'cases{k}'
        with name.open()as f,path.open('w')as v:
            z=subprocess.run([d/'cases','22','1'],stdin=f,stdout=v,stderr=subprocess.PIPE,check=True)
        r.append([k,z.stderr.decode().strip(),sha(path)])
        print(r[-1],flush=True)
        parent.P=F
        if k==16 and '--done16' in sys.argv:
            a=json.loads((F/'pack16.json').read_text())
            assert a['checked']['source']==sha(path) and a['checked']['bank']==sha(d/'bank')
            t-=a['cpu'];w-=a['wall']
        else:parent.run(d,gpu,k,'pack'+str(k))
    file=F/('odd.json' if data=='odd39' else 'mix.json' if data=='split39' else 'up.json' if upper else 'extra.json'if more else 'pack.json');v=dict(checked=r,cpu=parent.cpu()-t,wall=time.monotonic()-w,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if '--record'in sys.argv:file.write_text(json.dumps(v,indent=1)+'\n')
    assert json.loads(file.read_text())['checked']==r
if __name__=='__main__': check(*map(Path,sys.argv[1:3]))
