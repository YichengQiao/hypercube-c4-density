"""Check the three cardinality bounds by searching only for a forbidden-size family."""
from collections import defaultdict
from pathlib import Path
import json,sys,time

HERE=Path(__file__).resolve().parent

def edges(d):
    return [(x,x+2**i) for i in range(d) for x in range(2**d) if not x>>i&1]

def lookup(indices):
    tables=[]
    for pos in range(0,len(indices),8):
        row=[0]
        for j in indices[pos:pos+8]:
            bit=(1<<j) if j>=0 else 0
            row.extend([v|bit for v in row])
        tables.append(row)
    return tables

def move(word,tabs):
    return sum(tab[b] for tab,b in zip(tabs,word.to_bytes(len(tabs),"little")))

def shadows(d):
    big=edges(d);idx={e:i for i,e in enumerate(big)}
    small=edges(d-1);out=[]
    for j in range(d):
        for b in range(2):
            def vertex(x):
                h,l=divmod(x,2**j);return (2*h+b)*2**j+l
            emb=[idx[vertex(u),vertex(v)] for u,v in small]
            inv={k:i for i,k in enumerate(emb)}
            out.append((lookup(emb),lookup([inv.get(k,-1) for k in range(len(big))]),sum(1<<k for k in emb)))
    return out

def verify():
    start=time.process_time()
    s6=shadows(6);s7=shadows(7);e6=edges(6);e7=edges(7)
    idx={e:i for i,e in enumerate(e6)};idx7={e:i for i,e in enumerate(e7)}
    # A translation and the adjacent coordinate swaps generate all signed permutations.
    gen=[]
    for j in range(6):
        def f(x):
            if j==5:return x^1
            return x^((3<<j) if ((x>>j)^(x>>(j+1)))&1 else 0)
        gen.append(lookup([idx[tuple(sorted((f(x),f(y))))] for x,y in e6]))
    inp=json.loads((HERE.parent/"lift/six-x5.json").read_bytes())["checked"]
    report=json.loads((HERE/"seven.json").read_bytes())["checked"]
    cap=inp["cutoff"];costs={};roots=[]
    for fee,rep in inp["representatives"]:
        if rep in costs:
            assert costs[rep]==fee
            continue
        wave=[rep];costs[rep]=fee
        for x in wave:
            for t in gen:
                y=move(x,t)
                if y not in costs:costs[y]=fee;wave.append(y)
                else:assert costs[y]==fee
        roots.append(rep)
    assert len(costs)==28992 and len(roots)==6
    fibers=[defaultdict(list) for _ in range(12)]
    for x in costs:
        for i,(_,t,_) in enumerate(s6):fibers[i][move(x,t)].append(x)
    squares=[]
    for x in range(128):
        for i in range(7):
            for j in range(i):
                if not x&(1<<i|1<<j):
                    y,z=x|(1<<i),x|(1<<j);v=y|z
                    squares.append(sum(1<<idx7[e] for e in [(x,y),(x,z),(z,v),(y,v)]))
    assert len(squares)==672
    targets={12:4,100:4,128:7}
    # Fix one affordable bottom and one affordable side (the first side).
    # Enumerate exact *subsets of the forbidden cardinality*. A forced square
    # kills the subset. Other facets and unspecified edges impose no obligation.
    counts=[]
    for x in roots:
        want=targets[x.bit_count()];bottom=move(x,s7[12][0])
        sides=[]
        for q in range(12):
            candidates=fibers[10].get(move(x,s6[q][1]),[])
            sides.append([(move(c,s7[q][0]),move(c,s6[11][1])) for c in candidates])
        visits=0;consistent=0;illegal=0
        for anchor,pairs in enumerate(sides):
            for a,trace in pairs:
                root=bottom|a
                known=s7[12][2]|s7[anchor][2]
                domains=[]
                for j in range(anchor+1,12):
                    options=[w for w,_ in sides[j] if not ((root^w)&known&s7[j][2])]
                    if options:domains.append((s7[j][2],options))
                uppers=[move(c,s7[13][0]) for c in fibers[anchor].get(trace,[])]
                if uppers:domains.append((s7[13][2],uppers))
                domains.sort(key=lambda d:len(d[1]))
                def seek(depth,left,used,word):
                    nonlocal visits,illegal,consistent
                    visits+=1
                    if left==0:
                        consistent+=1
                        has=any(word&sq==sq for sq in squares)
                        illegal+=has
                        assert has,(x,anchor,hex(word))
                        return
                    for j in range(depth,len(domains)-left+1):
                        mask,opts=domains[j]
                        common=used&mask
                        for v in opts:
                            if not ((word^v)&common):seek(j+1,left-1,used|mask,word|v)
                seek(0,want-2,known,root)
        assert consistent==illegal
        counts.append([x.bit_count(),want,visits,consistent,illegal])
    for k,r in report["single_family"].items():
        w=int(r["witness"],16)
        assert all(w&f!=f for f in squares)
        p=[costs.get(move(w,pr),cap) for _,pr,_ in s7]
        assert p==r["costs"] and sum(p)==r["min_cost"]
        assert sum(v<cap for v in p)==targets[int(k)]-1
        # The true costs attain the best price allowed by these cardinalities.
        cheapest=min(q for x,q in costs.items() if x.bit_count()==int(k))
        assert sum(p)==(targets[int(k)]-1)*cheapest+(15-targets[int(k)])*cap
    u=min(min(r["min_cost"] for r in report["single_family"].values()),14*cap-report["mixed_refund"])
    assert u==report["minimum"]==3303497842367456
    checked=dict(classes=len(roots),labels=len(costs),forbidden_subsets=counts,
                 columns=["Q6 edges","forbidden cardinality","search states","consistent assignments","with C4"],
                 min_cost=u,squares_per_witness=len(squares))
    return dict(checked=checked,cpu_s=time.process_time()-start)

if __name__=="__main__":
    result=verify();p=HERE/"verified.json"
    if "--save" in sys.argv:p.write_text(json.dumps(result,indent=2)+"\n")
    else:assert json.loads(p.read_bytes())["checked"]==result["checked"]
    print(result)
