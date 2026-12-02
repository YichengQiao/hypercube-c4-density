"""Certificates that any allowed replacement of whole direction columns leaves specified squares."""
from collections import Counter
from itertools import combinations
import json,sys,time
from pathlib import Path
P=Path(__file__).resolve().parent

def matching(graph):
    mate={}
    def augment(x,seen):
        for y in graph.get(x,()):
            if y in seen:continue
            seen.add(y)
            if y not in mate or augment(mate[y],seen):
                mate[y]=x
                return True
        return False
    for x in graph:augment(x,set())
    assert len(mate)==len(set(mate.values())) and all(y in graph[x] for y,x in mate.items())
    return len(mate)

def analyze(g):
    dirs=[sum(x^y==1<<i for x,y in g) for i in range(8)]
    assert sorted(dirs)==[85]*7+[88]
    full=[(k,j) for x in range(256) for k,j in combinations(range(8),2) if not x&((1<<k)|(1<<j))
          and {(x,x+(1<<k)),(x,x+(1<<j)),(x+(1<<k),x+(1<<k)+(1<<j)),(x+(1<<j),x+(1<<k)+(1<<j))}<=g]
    tables=[]
    for i in range(8):
        d=1<<i;links=[]
        for j in range(8):
            L=[];v=1<<j
            if i!=j:
                for x in range(256):
                    if x&(d|v):continue
                    if (x,x+v) in g and (x+d,x+d+v) in g:
                        L.append((x,x+v) if x.bit_count()%2==0 else (x+v,x))
            links.append(L)
        tables.append(links)
    rows=[]
    for s in range(256):
        hits=[i for i in range(8) if s>>i&1]
        frozen=sum(not s&((1<<i)|(1<<j)) for i,j in full)
        bounds=[]
        for i in hits:
            graph={}
            for j,l in enumerate(tables[i]):
                if not s>>j&1:
                    for x,y in l:graph.setdefault(x,[]).append(y)
            bounds.append(matching(graph))
        extra=sum(max(0,k-128+dirs[i]) for i,k in zip(hits,bounds))
        rows.append([s,frozen,bounds,frozen+extra])
    summary=[]
    for size in range(9):
        subset=[r for r in rows if r[0].bit_count()==size]
        lower=[r[-1] for r in subset];best=min(lower)
        summary.append([size,len(subset),sum(k>0 for k in lower),sum(r[1]==0 and r[-1]>0 for r in subset),best,max(lower)])
    return dict(dirs=dirs,full=len(full),summary=summary,rows=rows)

def main(record):
    before=time.process_time();res={}
    for name in ['source-one','source-twentytwo','best-z0','best-z9']:
        entries=[tuple(map(int,line.split())) for line in (P/(name+'.edges')).read_bytes().splitlines()]
        g=set(entries);assert len(entries)==len(g)==683
        res[name]=analyze(g)
    dst=P/'boards.json'
    if record:dst.write_text(json.dumps(dict(checked=res,cpu=round(time.process_time()-before,3)),separators=(',',':'))+'\n')
    else:assert json.loads(dst.read_bytes())['checked']==res
    for name,table in res.items():print(name,table['summary'])
if __name__=='__main__':main('--record' in sys.argv)
