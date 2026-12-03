"""Repeat one stressful entire bank scan per quota using host only."""
from near import *
def run(d,g):
    t=cpu();w=time.monotonic();reports=[]
    exe=d/'host'
    subprocess.run(['g++','-std=c++20','-march=native','-O3',g/'scan.cpp','-o',exe],check=True)
    for i in [1,2,6,8,13]:
        ref=json.loads((D/f'far{i}.json').read_text())['checked']['rows'][0]
        a,b=[d/f'far{i}-0.{s}' for s in ['in','out']]
        assert sha(a)==ref['input'] and sha(b)==ref['output']
        with b.open()as f:
            best=max((list(map(int,r.split()))for r in f),key=lambda v:v[-2])
        with a.open()as f:
            q=next(f)
            row=next(itertools.islice(f,best[0],None))
        p=subprocess.run([exe,d/'bank','1','cpu'],input=(q+row).encode(),
            capture_output=True,check=True,timeout=60)
        result=list(map(int,p.stdout.split()))
        assert len(result)==len(best)==11 and result[0]==result[-1]==0
        assert all(best[k]==result[k]for k in (1,3,4,6,7,8,9,10))
        reports.append([i,best[0],result]);print(reports[-1],flush=True)
    save_file('cpu',reports,t,w)
if __name__=='__main__':run(*map(Path,sys.argv[1:3]))
