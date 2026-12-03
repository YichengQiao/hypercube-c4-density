"""Local profile-A search by maximum independent column replacement."""
from pathlib import Path
import random,time,sys,json,hashlib
from collections import Counter
D=Path(__file__).resolve().parent
rng=random.Random(685)
def move(x,i):return x^(1<<i)
def edge(x,i):return (x & ~(1<<i),i)
def sites(i):return [x for x in range(256) if x==edge(x,i)[0]]
def optimum(G,i,favor=None):
    # Build the graph of precisely the squares that can forbid two i-edges.
    adj={x:set()for x in sites(i)}
    for x,j in G:
        if j!=i and x in adj and (move(x,i),j) in G:
            y=move(x,j)
            adj[x].add(y);adj[y].add(x)
    gone=adj[favor] if favor!=None else set()
    active=set(adj)-gone
    # Randomize the side used for the alternating-path certificate in each component.
    remain=active.copy();left=set()
    while remain:
        q=[min(remain)];remain.remove(q[0])
        p=rng.randrange(2)
        for x in q:
            if x.bit_count()%2==p:left.add(x)
            for y in sorted(adj[x]&remain):
                remain.remove(y);q.append(y)
    match={}
    nb={x:sorted(adj[x]&active)for x in left}
    def augment(x,seen):
        for y in nb[x]:
            if y in seen:continue
            seen.add(y)
            if y not in match or augment(match[y],seen):
                match[y]=x;return True
        return False
    for x in sorted(left):augment(x,set())
    reachable=left-set(match.values());q=sorted(reachable);seen=set()
    for x in q:
        for y in nb[x]:
            seen.add(y)
            if match[y] not in reachable:
                reachable.add(match[y]);q.append(match[y])
    cover=seen|(left-reachable)
    keep=active-cover
    assert len(match)==len(cover) and all(not (adj[x]&keep) for x in keep)
    return {(x,i)for x in keep}
def main():
    start=time.process_time()
    H={(x,(x^y).bit_length()-1)for x,y in (map(int,l.split())for l in (D.parents[1]/'phase76/outside/best.edges').read_text().splitlines())if y-x<128}
    assert len(H)==598 and sorted(Counter(i for x,i in H).values())==[85]*6+[88]
    source=D.parents[1]/'phase80/walk.py'
    seeds=[H]
    def accept(u,js):
        t={(x,(x^y).bit_length()-1)for x,y in u}
        if js>=76 or sorted(Counter(i for x,i in t).values())==[85]*6+[88]:
            seeds.append(t)
    worker={'__name__':'initial','__file__':str(source),'accept':accept}
    t=source.read_text().split('        if len(Z)>=85:')[0]+"""        if len(Z)>=score or rng.random()<0.32:G=H;score=len(Z)
"""
    exec(t.replace('            inA+=','            accept(H,len(Z))\n            inA+='),worker)
    worker['run']()
    checked=set();ct=Counter();diam=0;nt=na=best=0
    for step in range(24000):
        if step%24==0:G=rng.choice(seeds);v=len(G)+len(optimum(G,7))
        i=rng.randrange(7)
        X={p for p in G if p[1]==i}
        F=(rng.choice([x for x in sites(i)if (x,i)not in X])if step%3 else None)
        Y=optimum(G,i,F)
        if len(G)-len(X)+len(Y)<594:continue
        Z=G-X|Y
        J=optimum(Z,7)
        h=hashlib.sha256(sum(1<<(x*8+i)for x,i in Z).to_bytes(256,'little')).hexdigest()
        a=len(Z)+len(J)
        if h not in checked:
            ct[a]+=1;checked.add(h)
            if len(Z)==598:
                nt+=1
                if sorted(Counter(i for x,i in Z).values())==[85]*6+[88]:
                    na+=1;best=max(best,len(J))
        diam=max(diam,len(H^Z))
        if a>=683:
            G=Z|set(sorted(J)[:683-len(Z)])
            (D/'683.edges').write_text(''.join('%d %d\n'% (x,move(x,j))for x,j in sorted(G)))
            break
        if a>=v or rng.random()<0.58**(v-a):G=Z;v=a
    o=dict(trials=step+1,seeds=len(seeds),histogram=sorted(ct.items()),max_changed=diam,tested598=nt,profileA=na,best_joins_in_A=best,
       digest=hashlib.sha256(''.join(sorted(checked)).encode()).hexdigest())
    out=dict(results=o,cpu_s=time.process_time()-start)
    r=D/'walk.json'
    if '--record'in sys.argv:r.write_text(json.dumps(out,indent=1)+'\n')
    else:assert json.loads(r.read_bytes())['results']==json.loads(json.dumps(o))
    print(out)
if __name__=='__main__':
    if not __debug__:raise ValueError
    main()
