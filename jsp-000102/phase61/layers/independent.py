"""Use an independent explicit matching lower bound, including repeated input orbits."""
from pathlib import Path
import argparse,json,subprocess,tempfile,time,resource,os
from audit import frole
from find import records
from trade import ES
from stacks import read,problem,assignments,changed
P=Path(__file__).resolve().parent
def newbank(G):
    h,dense,ordinary,*_=frole(G)
    reindex={old:i for i,old in enumerate(dense+ordinary+[h])}
    out=[0]*7
    for v,w in G:
        if v.bit_count()%2:v,w=w,v
        x=sum(1<<reindex[i] for i in range(7) if v&(1<<i))
        out[reindex[(v^w).bit_length()-1]]|=1<<(x%64)
    return str(len(G))+' '+' '.join(map(str,out))
def run(record):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});wall=time.monotonic()
    original=list(records((P/'spins.txt').read_bytes()))
    seeds,_=read()
    trades=json.loads((P/'trade.json').read_bytes())['checked']['provenance']
    moved=[(seeds[k]-{ES[v] for v in rm})|{ES[v] for v in add} for k,rm,add in trades]
    stats=[]
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'verify'
        subprocess.run(['g++','-O3','-mpopcnt','-std=c++20',str(P/'independent.cpp'),'-o',exe],check=True)
        for batch in (original,moved):
            data='\n'.join([str(len(batch)),*map(newbank,batch)])+'\n'
            answer=list(map(int,subprocess.check_output([exe],input=data.encode()).split()))
            ns=[sum(len(g)==w for g in batch) for w in [298,299,300]]
            assert answer[0]==4608*(ns[0]*ns[2]+ns[1]*(ns[1]+1)//2)
            stats.append([ns,answer])
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    usage=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),wall=round(time.monotonic()-wall,3),
               peak_KiB=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,u.ru_maxrss))
    if record:(P/'independent.json').write_text(json.dumps(dict(checked=stats,cost=usage),indent=1)+'\n')
    else:assert json.loads((P/'independent.json').read_bytes())['checked']==stats
    print(stats,usage)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');run(p.parse_args().record)
