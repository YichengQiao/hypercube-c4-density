"""Physical matching witnesses derived by augmenting paths in different orders."""
from pathlib import Path
import random,json,itertools,time,hashlib,sys
D=Path(__file__).resolve().parent
def phys(g):
    E=set()
    for x in range(64):
        for d in range(6):
            if x>>d&1:continue
            u=x%2**d+(x>>(d+1))*2**d
            if g[d]>>u&1:E.add((x,x+2**d))
    return E
def match(es,rr,bad=set()):
    adj={x:[]for x in range(64)if x.bit_count()%2==0 and x not in bad}
    for x,y in sorted(es):
        if x in bad or y in bad:continue
        if x not in adj:x,y=y,x
        adj[x].append(y)
    seq=list(adj);rr.shuffle(seq)
    for a in adj.values():rr.shuffle(a)
    mates={}
    def dfs(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in mates or dfs(mates[y],seen):
                mates[y]=x;return True
        return False
    for x in seq:dfs(x,set())
    return sorted([min(x,y),max(x,y)]for y,x in mates.items())
def used(M):
    u=set(itertools.chain.from_iterable(M));assert len(u)==2*len(M)
    return u
def packing(id,board):
    c=board['boards'][id]
    row=board['rows'][c['row']-650718]
    H={x for x in range(64)if not row[0]>>x&1}
    G=[row[1:7],row[7:13],*c['far']]
    assert len(H)==52 and all(sum(t.bit_count()for t in col)==85 for col in zip(*G))
    E=[phys(g)for g in G]
    assert len(E[0])+len(E[1])==246 and len(E[2])==len(E[3])==132
    selected={(x,x+128)for x in H}
    for off,s in zip([0,128,64,192],E):selected.update((x+off,y+off)for x,y in s)
    assert len(selected)==562
    for i,j in itertools.combinations([2**k for k in range(8)],2):
        for x in range(256):
            if x&(i|j):continue
            assert not {(x,x+i),(x,x+j),(x+i,x+i+j),(x+j,x+i+j)}<=selected
    graph=sum(1<<(8*x+(y-x).bit_length()-1)for x,y in selected)
    rel=[E[0]&E[2],E[1]&E[3],E[2]&E[3]]
    rr=random.Random(72850+id)
    for trial in range(1,20000):
        left,right=[match(s,rr)for s in rel[:2]]
        W=H-used(left)-used(right)
        third=match(rel[2],rr,W)
        if sum(map(len,[left,right,third,W]))<72:continue
        for pairs,es in zip([left,right,third],rel):
            assert not W&used(pairs)and all(tuple(z)in es for z in pairs)
        print(id,trial,list(map(len,[left,right,third,W])))
        return dict(row=c['row'],m=[left,right,third],W=sorted(W),occupied=hex(graph),trial=trial)
    raise ValueError(id)
def run():
    t=time.process_time();src=json.loads((D/'boards.json').read_bytes())['checked']
    doc=[packing(i,src)for i in range(3)]
    path=D/'pack.json'
    if '--record'in sys.argv:path.write_text(json.dumps(dict(checked=doc,cpu_s=time.process_time()-t),indent=2)+'\n')
    else:assert doc==json.loads(path.read_text())['checked']
if __name__=='__main__':run()
