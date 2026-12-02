"""Real full-profile A graphs with few squares, used only as negative controls."""
from stacks import *
from pair import act
from find import square_hist,raw_edges,save
import subprocess,tempfile,os,time,sys
def run(record):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});start=time.monotonic();K,ps=read()
    sel=[r for r in ps if r[2]==52]
    inp=[str(len(sel))];graphs=[]
    for i,j,n,t,*p in sel:
        L=K[i];U=act(K[j],t,p);common=L&U;graphs.append((L,U));inp.append(str(len(common)))
        inp.extend(f'{x} {y}' for x,y in sorted(common))
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'min'
        subprocess.run(['g++','-O3','-std=c++20',str(P/'negative.cpp'),'-o',exe],check=True)
        lines=subprocess.check_output([exe],input=('\n'.join(inp)+'\n').encode()).decode().splitlines()
    cand=[]
    for k,(l,(L,U)) in enumerate(zip(lines,graphs,strict=True)):
        m,s=l.split();C={i for i,b in enumerate(s) if b=='1'}
        G=L|{(x+128,y+128) for x,y in U}|{(x,x+128) for x in C}
        h=square_hist(G,8);spectrum=[sum(x^y==1<<d for x,y in G) for d in range(8)]
        assert len(C)==85 and h[4]==int(m)>=9 and spectrum==[85]*6+[88,85]
        cand.append((h[4],k,G,spectrum,h))
    n,k,G,sp,h=min(cand,key=lambda z:z[:2])
    save('A-with-squares.edges',raw_edges(G),record)
    facts=dict(winner=sel[k],edges=len(G),counts=[[u,v] for u,v in sorted(Counter(r[0] for r in cand).items())],
               spectrum=sp,squares=h)
    cost=dict(cpu=round(time.process_time()+sum(resource.getrusage(resource.RUSAGE_CHILDREN)[:2]),3),wall=round(time.monotonic()-start,3),
              peak_KiB=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
    if record:(P/'negative.json').write_text(json.dumps(dict(checked=facts,cost=cost),indent=1)+'\n')
    else:assert json.loads((P/'negative.json').read_bytes())['checked']==facts
    print(facts,cost)
if __name__=='__main__':run('--record' in sys.argv)
