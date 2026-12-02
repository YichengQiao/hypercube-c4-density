"""Truth-table enumeration of heavy-side stack assignments and an inverse-placement matching proof."""
import os,json,time,resource,subprocess,tempfile,sys
from pathlib import Path
from stacks import read,problem,changed
from pair import word
P=Path(__file__).resolve().parent
lower=[sum(1<<v for v in range(128) if not v>>i&1) for i in range(7)]
def physical(g):
    d=[0]*7
    for x,y in g:
        i=(x^y).bit_length()-1;assert y==x^(1<<i) and x<y
        d[i]|=1<<x
    for i in range(7):
        for j in range(i):
            assert not(d[i]&d[j]&(d[i]>>(1<<j))&(d[j]>>(1<<i)))
    w=len(g);assert d[6].bit_count()==1539-5*w
    for i in range(6):
        lo=sum((b&lower[i]).bit_count() for j,b in enumerate(d) if j!=i)
        hi=w-d[i].bit_count()-lo
        assert sorted((lo,hi))==([128,129] if i<3 else [128,128])

def table(groups,naes):
    n=len(groups);states=1<<(n-1);allones=(1<<states)-1
    # Bit k corresponds to flip assignment 2*k, with group zero fixed to zero.
    high=[0]
    for j in range(1,n):
        step=1<<(j-1)
        high.append((allones//((1<<(2*step))-1))*(((1<<step)-1)<<step))
    alive=allones
    for clause in naes:
        pos=neg=0
        for j,s in clause:
            bits=high[j] if s==0 else allones^high[j]
            pos|=bits;neg|=allones^bits
        alive&=pos&neg
    while alive:
        b=alive&-alive;yield (b.bit_length()-1)*2;alive^=b
def main(record):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});tic=time.monotonic()
    roots,prs=read();payload=[str(len(roots))];choices=[]
    for g in roots:
        st,groups,c=problem(g);sol=list(table(groups,c));choices.append(len(sol));payload.append(str(len(sol)))
        for k in sol:
            v=changed(g,st,groups,k);physical(v);payload.append(' '.join(map(str,word(v))))
    payload.append(str(len(prs)));payload.extend(' '.join(map(str,r)) for r in prs)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'proof'
        subprocess.run(['g++','-std=c++20','-O3','-mpopcnt',str(P/'stack_proof.cpp'),'-o',exe],check=True)
        raw=list(map(int,subprocess.check_output([exe],input=('\n'.join(payload)+'\n').encode()).split()))
    facts=dict(families=len(roots),assignments=sum(choices),max_assignments=max(choices),placements=sum(raw),
               first_greedy=raw[0],second_greedy=raw[1],scalar=raw[2])
    assert facts['assignments']==3983 and facts['placements']==2384236
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),wall=round(time.monotonic()-tic,3),peak_KiB=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,u.ru_maxrss))
    if record:(P/'stack-audit.json').write_text(json.dumps(dict(checked=facts,cost=cost),indent=1)+'\n')
    else:assert json.loads((P/'stack-audit.json').read_bytes())['checked']==facts
    print(facts,cost)
if __name__=='__main__':main('--record' in sys.argv)
