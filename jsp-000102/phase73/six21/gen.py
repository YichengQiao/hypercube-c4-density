"""Generate the two omitted min-21 spectra on both rooted splits."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent;J=D.parents[1]
E=J/'phase72/min21'
sys.path.insert(0,str(E))
import layers,layers54
from layers import cpu,argparse,subprocess,resource,tempfile,time,gzip,json,hashlib,re
def run(o):
    w=o.work
    w.mkdir(exist_ok=True)
    t=cpu()
    s=layers if o.split==53 else layers54
    text=s.code()
    target='w!=Sig{21,21,21,23,23}&&w!=Sig{21,21,21,21,25}&&w!=Sig{21,22,22,22,22}'
    assert text.count(target)==1
    text=text.replace(target,'w!=Sig{21,21,21,22,24}&&w!=Sig{21,21,22,22,23}')
    exe=w/f'run{o.split}'
    subprocess.run(['g++','-O3','-march=native','-std=c++20','-I'+str(J/'phase64/census'),'-x','c++','-','-o',exe],input=text.encode(),check=True)
    out=w/f'{o.split}-{o.stride}.txt'
    with out.open('wb')as f:
        q=subprocess.run([exe,'130',str(o.stride),str(int(o.stride>1))],input=s.inp(),stdout=f,stderr=subprocess.PIPE,timeout=o.time,check=True)
    with out.open('rb')as f:sha=hashlib.file_digest(f,'sha256').hexdigest()
    v=q.stderr.decode().split()
    print(v,sha,round(cpu()-t,3),flush=True)
    if o.stride==1:
        data=dict(checked=dict(source=hashlib.sha256(text.encode()).hexdigest(),counts=v[:-1],sha=sha),
                  cpu_s=round(cpu()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        f=D/f'{o.split}.json'
        if o.record:f.write_text(json.dumps(data,indent=2)+'\n')
        assert json.loads(f.read_bytes())['checked']==data['checked']
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('work',type=Path);p.add_argument('split',type=int,choices=(53,54));p.add_argument('--stride',type=int,default=1)
    p.add_argument('--time',type=int,default=480);p.add_argument('--record',action='store_true')
    run(p.parse_args())
