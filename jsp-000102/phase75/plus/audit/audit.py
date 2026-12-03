"""Brute local falsification tests for the two-deletion argument. No SAT modules."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
import sys,json,time
def edge(x,y):return tuple(sorted((x,y)))
def through(e):
    x,y=e
    return [frozenset([edge(x,x^i),edge(y,y^i),edge(x^i,y^i)])for i in (1<<j for j in range(7)) if i!=x^y]
def geometric():
    # Orient each removed edge with T first and U second. Fix the first by a cube isometry.
    e=(0,1);counts=Counter();exams=0
    for t in range(128):
        for bit in range(7):
            u=t^(1<<bit);f=edge(t,u)
            if f==e or t==1 or u==0:continue
            exams+=1
            def maps(a,b):
                return {q:r for r in through(a) if b not in r for q in r if not ({1,u}&set(q))}
            a,b=maps(e,f),maps(f,e)
            meet=set(e)&set(f);opts=sorted(set(a)&set(b))
            if meet:
                assert all(meet.issubset(set(q)) for q in opts)
                continue
            for h in combinations(opts,3):
                assert len({a[q]for q in h})<3 or len({b[q]for q in h})<3
            for x,y in combinations(opts,2):
                if a[x]==a[y] or b[x]==b[y]:continue
                supported=a[x]|a[y]|b[x]|b[y]
                full=any(r.issubset(supported)for q in supported for r in through(q))
                if bit==0:
                    assert full
                    counts['parallel_forced_full']+=1
                else:
                    assert not full and t.bit_count()==1 and t!=1 and t!=1<<bit
                    assert {x,y}=={edge(0,1<<bit),edge(t,t^1)}
                    counts['canonical_nonparallel']+=1
    assert counts['canonical_nonparallel']==6*5
    return dict(oriented_second_edges=exams,counts=counts)

def arms():
    counts=Counter()
    for c in range(2):
        bits=[]
        for x,b,z,u,v in product(range(2),repeat=5):
            if u and b==x or (u and v and b^z^c):continue
            bits.append((x,1-x,b,z,x^u,x^v,b^u,z^(1-v),u,v))
        for rows in combinations_with_replacement(bits,4):
            S=list(map(sum,zip(*rows)))
            for y,s,a in product(range(2),repeat=3):
                lo=(2,2,4-c,5-y-2*c,3+a,4-s,3-a-c,5-(y^(1-s))-2*c)
                if any(S[i]!=lo[i]for i in (0,1,2,4,6)):continue
                if any(S[i]<lo[i]for i in (3,5,7)):continue
                assert (c,y,s,a,S[8])==(1,1,1,0,1)
                counts[S[9]]+=1
                # The signed-degree argument proves v on A,B,C is 0,0,1,
                # and that folded lower degree at 1 is exactly 5.
                if S[5]==3:assert not all(v==u for x,_,b,z,_,_,_,_,u,v in rows if x or u)
    assert counts
    return sorted(counts.items())
def main():
    t=time.process_time()
    result=json.loads(json.dumps(dict(geometry=geometric(),arm_multisets_by_v=arms())))
    out=dict(result=result,cpu_s=time.process_time()-t)
    f=Path(__file__).with_name("audit.json")
    if "--record" in sys.argv:f.write_text(json.dumps(out,indent=2)+"\n")
    else:assert json.loads(f.read_text())['result']==result
    print(out)
if __name__=="__main__":main()
