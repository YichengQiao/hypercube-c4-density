"""Generate Q7 inputs and record the exact untrimmed common-matching minimum."""
import argparse,gzip,hashlib,json,os,sys,subprocess,tempfile,time,resource
from pathlib import Path
HERE=Path(__file__).resolve().parent
from cube import local_facet

def bank(G):
    row=[0]*7
    for x,y in G:
        d=(x^y).bit_length()-1;v=x if x.bit_count()%2==0 else y
        row[d]|=1<<(v&63)
    return row

def make(bits):
    return {(x,x+(1<<i)) for x in range(128) for i in range(7) if not x>>i&1 and
        (((x&((1<<i)-1)).bit_count()&1)^int(bits[x])^int(bits[x^(1<<i)]))}

def transform(lower,z):
    n,t,h,*axes=z
    T=[t^sum((x>>i&1)<<axes[i] for i in range(7)) for x in range(128)]
    return {tuple(sorted((T[x],T[y]))) for x,y in lower}

def main(record):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as temp:
        tmp=Path(temp)
        for prog in ['spins','scan']:
            subprocess.run(['g++','-O3','-mpopcnt','-std=c++20',str(HERE/(prog+'.cpp')),'-o',tmp/prog],check=True)
        restart,weight,bits=subprocess.check_output([tmp/'spins']).decode().split()
        mother=make(bits);assert len(mother)==int(weight)==304
        labels=[(s,i) for s,n in enumerate((46,87)) for i in range(1,n)]
        all_layers=[local_facet(*tag) for tag in labels]
        assert len(all_layers)==131 and all(len(g)==299 for g in all_layers)
        payload=[str(len(labels))]+[' '.join(map(str,bank(g))) for g in [mother,*all_layers]]
        raw=subprocess.check_output([tmp/'scan'],input=('\n'.join(payload)+'\n').encode()).decode()
    rows=[]
    for tag,l in zip(labels,raw.splitlines(),strict=True):
        counts=list(map(int,l.split()));assert len(counts)==22
        rows.append(dict(side=tag[0],index=tag[1],admissible=counts[0],marked=counts[1],all=counts[2:12],A=counts[12:22]))
    stats=dict(restart=int(restart),bits=bits,edges=weight,rows=rows,placements=len(labels)*645120,
        admissible=sum(r['admissible'] for r in rows),marked=sum(r['marked'] for r in rows),
        min_all=min(r['all'][0] for r in rows),min_A=min(r['A'][0] for r in rows))
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    usage=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),wall=round(time.monotonic()-start,3),
        peak_KiB=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,u.ru_maxrss))
    dest=HERE/'scan.json'
    if record:dest.write_text(json.dumps(dict(checked=stats,cost=usage),separators=(',',':'))+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==stats
    from collections import Counter
    print(stats['placements'],stats['admissible'],stats['marked'],Counter(r['all'][0] for r in rows),Counter(r['A'][0] for r in rows),usage)
if __name__=='__main__':main('--record' in sys.argv)
