"""Physical exchange normal form. Counts and exhaustive graph controls need only Python 3.11+."""
import itertools, json, sys, hashlib, time
from pathlib import Path
D=Path(__file__).resolve().parent

def hall(adj):
    """Return a deficient set or the largest tight set, with an explicit certificate."""
    back={}
    def path(u,seen):
        for v in sorted(adj[u]):
            if v in seen:continue
            seen.add(v)
            if v not in back or path(back[v],seen):
                back[v]=u
                return True
        return False
    for u in sorted(adj):
        seen=set()
        if not path(u,seen):
            bad={u}|{back[z] for z in seen}
            assert set().union(*(adj[t]for t in bad))==seen and len(seen)<len(bad)
            return bad, True
    m={u:v for v,u in back.items()}
    assert len(m)==len(adj)
    pool=set().union(*adj.values())-set(back)
    rank={v:0 for v in pool};succ={}
    while True:
        cur={v:min(adj[u]&pool) for v,u in back.items() if v not in rank and adj[u]&pool}
        if not cur:break
        rank.update({v:1+rank[t] for v,t in cur.items()})
        succ.update(cur);pool.update(cur)
    bad=set(adj)-{back[v] for v in succ}
    assert set().union(*(adj[u] for u in bad))=={m[u]for u in bad}
    assert all(m[u] in adj[u] and (u in bad or (succ[m[u]] in adj[u] and rank[m[u]]>rank[succ[m[u]]]))for u in adj)
    return bad,False

def exhaustive():
    hist=[0,0,0]
    for m in range(1<<12):
        adj={k:{j for j in range(4)if m>>(4*k+j)&1} for k in range(3)}
        neg=False;ties=set()
        for r in range(1,8):
            u={i for i in adj if r>>i&1}
            b=len(set().union(*(adj[i]for i in u)))-len(u)
            if b==0:ties.update(u)
            if b<0:neg=True
        bad,flag=hall(adj)
        assert flag==neg and (neg or bad==ties)
        hist[0 if neg else 1 if bad else 2]+=1
    return hist

def edge(x,i):return 8*(x & ~(1<<i))+i
def signs(k):return (k//8).bit_count()&1
all_edges={edge(x,i) for x in range(256) for i in range(8)}
squares=[(edge(x,i),edge(x^(1<<j),i),edge(x,j),edge(x^(1<<i),j))
           for i,j in itertools.combinations(range(8),2)for x in range(256)
           if x & (1<<i | 1<<j)==0]
assert len(all_edges)==1024 and len(squares)==1792
def inspect(g):
    assert g<=all_edges
    adj={u:set()for u in all_edges-g}
    for f in squares:
        missing=[u for u in f if u not in g]
        assert missing
        if len(missing)==1:
            k=missing[0];v=f[f.index(k)^1]
            assert signs(k)!=signs(v)and k%8==v%8
            adj[k].add(v)
    return adj
def counts(g):return [sum(k%8==j for k in g)for j in range(8)]
def flip(g,d):return {edge(k//8 ^ 255 ^(1<<d),k%8)for k in g}
def normalize(g):
    directions=counts(g);start=sum(map(signs,g))
    turns=steps=added=0
    while True:
        score=sum(map(signs,g))
        adj=inspect(g);tight=[]
        for d in range(8):
            right={k for k in g if k%8==d and signs(k)}
            left={k for k in g if k%8==d and not signs(k)}
            gap=len(left)-len(right)
            if gap<0:
                turns+=1;g=flip(g,d)
                break
            if len(left)+len(right)<64:continue
            for s in [0,1]:
                a={k:v for k,v in adj.items()if k%8==d and signs(k)==s}
                u,deficient=hall(a)
                if deficient and len(g)==682:
                    v=set().union(*(a[k]for k in u));improved=(g-v)|u
                    inspect(improved);assert len(improved)>=683
                    raise ValueError(sorted(improved))
                if s and deficient:raise ValueError("opposite test requires weak Hall here")
                if s:tight.append([gap,len(u)])
                if len(u)>(gap if s else 0):
                    v=set().union(*(a[k]for k in u))
                    v.update(sorted((left if s else right)-v)[:len(u)-len(v)])
                    g=(g-v)|u
                    if s:g=flip(g,d);turns+=1
                    steps+=1;added+=len(u)
                    break
            else:continue
            break
        else:break
        assert counts(g)==directions and sum(map(signs,g))<score
    return dict(counts=directions,initial=start,final=score,turns=turns,swaps=steps,
                additions=added,gapsAndOppositeTight=tight,
                physicalSha=hashlib.sha256(bytes(int(u in g)for u in range(2048))).hexdigest())

def cycle():
    # On axis 7 leave out the three even sites of a six-cycle in two identical sheets.
    c=[0,1,3,7,6,4]
    g={edge(x,7)for x in range(128)if x not in c[::2]}
    for a,b in zip(c,c[1:]+c[:1]):
        for x in (a,a+128):g.add(edge(x,(a^b).bit_length()-1))
    adj=inspect(g);a={k:v for k,v in adj.items()if k%8==7}
    assert sorted(map(len,a.values()))==[2]*3 and hall(a)==(set(a),False)
    fixed=g|set(a);fixed-=set().union(*a.values())
    inspect(fixed);assert counts(g)==counts(fixed)
    return [len(g),len(a),len(set().union(*a.values()))]

def check():
    t=time.process_time()
    obj=dict(exhaustive=exhaustive(),cycle=cycle(),controls={})
    for n in ('A682','D682','nonodd'):
        lines=(D.parents[1]/'phase74/walk'/f'{n}.edges').read_text().splitlines()
        g=set()
        for l in lines:
            a,b=map(int,l.split())
            assert 0<=a<b<256 and (a^b).bit_count()==1
            g.add(edge(a,(a^b).bit_length()-1))
        assert len(g)==len(lines)==682
        obj["controls"][n]=normalize(g)
    out=dict(checked=obj,cpu_seconds=time.process_time()-t)
    print(json.dumps(out,indent=2))
    if '--record'in sys.argv:(D/"checked.json").write_text(json.dumps(out,indent=2)+'\n')
    else:assert json.loads((D/"checked.json").read_text())['checked']==obj
if __name__=='__main__':check()
