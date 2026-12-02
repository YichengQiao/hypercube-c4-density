"""Rebuild the labelled physical Q7 witnesses with a fixed PRNG seed and check every square."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import argparse,hashlib,json,os,subprocess,tempfile,time,resource
P=Path(__file__).resolve().parent

def edges(n):
    return [(x,x+(1<<i)) for i in range(n) for x in range(1<<n) if not x&(1<<i)]

def square_hist(G,n):
    h=[0]*5
    for a,b in combinations((1<<i for i in range(n)),2):
        for x in range(1<<n):
            if x&(a|b):continue
            q=((x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b))
            h[sum(e in G for e in q)]+=1
    return h

def role(G):
    e=len(G);d=[sum(x^y==1<<i for x,y in G) for i in range(7)]
    h=d.index(1539-5*e)
    row=[[sum(x>>i&1==y>>i&1==v for x,y in G) for v in (0,1)] for i in range(7)]
    dense=[i for i in range(7) if i!=h and sorted(row[i])==[128,129]]
    normal=[i for i in range(7) if i!=h and row[i]==[128,128]]
    assert len(dense)==len(normal)==3 and 246<=sum(row[h])<=264
    return h,dense,normal,row,d

def records(data):
    for l in data.decode().splitlines():
        f=l.split()
        if f[0]!='word':continue
        e,h,t,weight=map(int,f[1:5]);bits=list(map(int,f[5]));rem=set(map(int,f[6:]))
        G={(x,y) for x,y in edges(7) if 
           (((x% (x^y)).bit_count() +bits[x]+bits[y])&1)}
        assert len(G)==weight and len(rem)==weight-e
        for m in rem:
            x,i=divmod(m,8);G.remove((x,x^(1<<i)))
        assert len(G)==e and role(G)[0]==h and not square_hist(G,7)[4]
        yield G

def save(name,data,record):
    f=P/name
    if record:f.write_bytes(data)
    else:assert f.read_bytes()==data

def raw_edges(G):return ''.join(f'{x} {y}\n' for x,y in sorted(G)).encode()

def run(record):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});wall=time.monotonic()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'find'
        subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',str(P/'find.cpp'),'-o',exe],check=True)
        raw=subprocess.check_output([exe,'18000','160'])
    save('spins.txt',raw,record)
    stats=Counter();unique=set()
    for G in records(raw):
        e=len(G)
        if not stats[e]:save(f'layer{e}.edges',raw_edges(G),record)
        stats[e]+=1;unique.add(frozenset(G))
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    d=dict(labelled=dict(sorted(stats.items())),distinct_edge_sets=len(unique),last=raw.decode().splitlines()[-1],sha256=hashlib.sha256(raw).hexdigest())
    d=json.loads(json.dumps(d))
    cost=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),wall=round(time.monotonic()-wall,3),peak_KiB=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,u.ru_maxrss))
    dest=P/'find.json'
    if record:dest.write_text(json.dumps(dict(checked=d,cost=cost),indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==d
    print(d,cost,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');run(p.parse_args().record)
