"""Whole-bank tests on CPU, without 131 preprocessing (even index 11)."""
from run import *
import itertools
def cpu_test(d,g):
    t=cpu();w=time.monotonic();reports=[]
    exe=d/'host'
    subprocess.run(['g++','-std=c++20','-march=native','-O3',g/'scan.cpp','-o',exe],check=True)
    for i in [0,3,4,5,7,9,10,11,12]:
        if i==11:
            b=d/'sweep0.out'
            assert sha(b)==json.loads((D/'sweep0.json').read_text())['checked']['output']
            a=d/'cases11'
            assert sha(a)==json.loads((D/'group11.json').read_text())['checked']['sha']
        else:
            ref=json.loads((D/f'far{i}.json').read_text())['checked']['rows'][0]
            a,b=[d/f'far{i}-0.{s}' for s in ['in','out']]
            assert sha(a)==ref['input'] and sha(b)==ref['output']
        with b.open()as f:
            best=max((list(map(int,r.split()))for r in f),key=lambda v:v[-2])
        with a.open()as f:
            q='44 44 44 42 42 47\n' if i==11 else next(f)
            row=next(itertools.islice(f,best[0],None))
        p=subprocess.run([exe,d/'bank','1','cpu'],input=(q+row).encode(),
            capture_output=True,check=True,timeout=60)
        result=list(map(int,p.stdout.split()))
        assert len(result)==len(best)==11 and result[0]==result[-1]==0
        assert all(best[k]==result[k]for k in ((9,10) if i==11 else (1,3,4,6,7,8,9,10)))
        reports.append([i,best[0],result]);print(reports[-1],flush=True)
    near.save_file('cpu',reports,t,w)
if __name__=='__main__':cpu_test(*map(Path,sys.argv[1:3]))
