"""Fixed-step eight-direction exchanges, with a separate physical check of every published incumbent."""
import argparse, hashlib, itertools, json, os, resource, subprocess, tempfile, time
from pathlib import Path
P=Path(__file__).resolve().parent
E=sorted((x,x+2**j) for x in range(256) for j in range(8) if not x>>j&1)
Q=[((x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)) for x in range(256)
   for a,b in itertools.combinations([1<<j for j in range(8) if not x>>j&1],2)]
I={e:[] for e in E}
for square in Q:
    for e in square:I[e].append(square)
TARGET=[88]+[85]*7
def get(file):
    rows=[tuple(map(int,line.split())) for line in file.read_bytes().splitlines()]
    assert len(set(rows))==len(rows) and set(rows)<=set(E)
    return set(rows)
def text(g):return ''.join(f'{x} {y}\n' for x,y in sorted(g))
def facts(g):
    h=[0]*5
    for q in Q:h[sum(e in g for e in q)]+=1
    sizes=[sum(x^y==1<<j for x,y in g) for j in range(8)]
    return dict(edges=len(g),sizes=sizes,occupancies=h,D=sum(h[::2]),Z=h[0],full=h[4])
def normalize(g):
    degree=facts(g)['sizes'];heavy=degree.index(max(degree))
    def sw(x):
        return x^(1|(1<<heavy)) if heavy and (x&1)!=(x>>heavy&1) else x
    h={tuple(sorted((sw(x),sw(y)))) for x,y in g}
    for i,n in enumerate(TARGET):
        col=[e for e in E if e[0]^e[1]==1<<i]
        while len(h.intersection(col))>n:
            e=min(h.intersection(col),key=lambda e:(-sum(all(b in h for b in q) for q in I[e]),e));h.remove(e)
    for i,n in enumerate(TARGET):
        col=[e for e in E if e[0]^e[1]==1<<i]
        while len(h.intersection(col))<n:
            e=min(set(col)-h,key=lambda e:(sum(all(b==e or b in h for b in q) for q in I[e]),e));h.add(e)
    assert facts(h)['sizes']==TARGET
    return h
def run(rounds,steps,record):
    start=time.monotonic();os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    deals={};winner={}
    with tempfile.TemporaryDirectory() as t:
        exe=Path(t)/'walk'
        subprocess.run(['g++','-O3','-std=c++20',str(P/'walk.cpp'),'-o',exe],check=True)
        for index,name in enumerate(['one','twentytwo','legal']):
            inp=get(P/('source-'+name+'.edges'));base=normalize(inp);seed=62001+index
            begin=time.monotonic();q=subprocess.check_output([exe,str(seed),str(rounds),str(steps)],input=' '.join(str(int(e in base)) for e in E).encode())
            history=[];local={}
            for row in q.decode().splitlines():
                rd,step,z,d,n,word=row.split();z,d,n=map(int,(z,d,n))
                graph={e for e,bit in zip(E,word) if bit=='1'}
                actual=facts(graph)
                assert len(word)==len(E) and actual['sizes']==TARGET and (z,d,n)==(actual['Z'],actual['D'],actual['full'])
                history.append([int(rd),int(step),z,d,n])
                for k in range(min(12,z)+1):
                    if d>=53 and (k not in local or local[k]>n):local[k]=n
                for k in [0,9]:
                    if (d>=53 and z>=k or n==0) and (k not in winner or n<winner[k][0]):
                        winner[k]=[n,graph,name,history[-1]]
            deals[name]=dict(seed=seed,original=facts(inp),start=facts(base),frontier=local,incumbents=history)
    assets={}
    for key,(n,g,name,log) in winner.items():
        f=P/f'best-z{key}.edges'
        if record:f.write_text(text(g))
        else:assert get(f)==g
        assets[str(key)]=dict(source=name,event=log,sha256=hashlib.sha256(text(g).encode()).hexdigest(),**facts(g))
    checked=json.loads(json.dumps(dict(rounds=rounds,steps=steps,starts=deals,winners=assets)))
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),wall=round(time.monotonic()-start,3),
              peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    dest=P/'search.json'
    if record:dest.write_text(json.dumps(dict(checked=checked,cost=cost),indent=1)+'\n')
    elif dest.is_file():
        old=json.loads(dest.read_bytes())['checked']
        if (old['rounds'],old['steps'])==(rounds,steps):assert old==checked
    print(assets,cost,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--rounds',type=int,default=240);p.add_argument('--steps',type=int,default=20000);p.add_argument('--record',action='store_true')
    a=p.parse_args();run(a.rounds,a.steps,a.record)
