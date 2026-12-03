"""Check signed prices directly on labelled physical faces and 8-bit stars (no solver)."""
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from math import comb
import argparse,json,time,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=(0,15,51)
V=[x for x in range(256) if x.bit_count()%2==0]
def symmetries():
    # Match the two differences from each possible image of the first root by bit columns.
    source=[(bool(15&(1<<i)),bool(51&(1<<i))) for i in range(8)]
    out=[]
    for a,b,c in permutations(ROOT):
        target=[(bool((a^b)&1<<i),bool((a^c)&1<<i)) for i in range(8)]
        keys=sorted(set(source))
        for choices in product(*(permutations([i for i,v in enumerate(target) if v==k]) for k in keys)):
            p=[0]*8
            for k,images in zip(keys,choices):
                for s,t in zip([i for i,v in enumerate(source) if v==k],images,strict=True):p[s]=t
            image=[sum(1<<p[i] for i in range(8) if v>>i&1) for v in range(256)]
            assert {image[r]^a for r in ROOT}==set(ROOT)
            out.append((a,image))
    assert len(out)==96 and len({tuple(v^a for v in m) for a,m in out})==96
    return out
G=symmetries()
def blocked(x,m,y,n):
    d=x^y
    return d.bit_count()==2 and (m&n&d)==d
def stages():
    odd={(D,s) for D in range(256) if D.bit_count()==2 for s in sorted({x&D for x in ROOT})
          if sum(y&D==s for y in ROOT)%2}
    assert len(odd)==52
    marks={}
    for x in V:
        if x in ROOT:continue
        for m in range(256):
            if m.bit_count()!=4 or any(blocked(x,m,r,255) for r in ROOT):continue
            subset={(i|j,x&(i|j)) for i,j in combinations([1<<a for a in range(8) if m>>a&1],2)}
            k=len(subset&odd)
            if k>=5:marks[x,m]=k
    assert len(marks)==735
    return marks
def cost_table(row):
    x0,m0=row['mark'];G0=[(s,t) for s,t in G if t[x0]^s==x0 and t[m0]==m0]
    data=defaultdict(Counter);degree=Counter();rhs=0
    for label,w in row['prices']:
        z,D,*tail=label
        if z==9:
            degree[D]+=w
            rhs+=w*{8:3,6:35,5:89,4:1}[D];continue
        base,*a=tail
        assert D.bit_count()==z and (D&base)==0
        cells={(t[D],(t[base]^s)&~t[D]) for s,t in G0}
        if z==0:val=1
        elif z in (2,3):assert w<=0;val=1
        else:
            assert z==6 and w<=0
            n=sum(r&~D==base for r in ROOT)
            # For c full vertices in a single side of Q6, c<=4 by the pair-distance bound.
            # Check all star-count possibilities against the published bound and the actual residue.
            a3,ac,al=a
            val=max(a3*S+ac*c+al*L for c in range(n,5) for L in (0,1) for S in range(161)
                    if (4*S+2*c<=632+5*L and (S+L-c-32)%3==0))
        rhs+=w*val*len(cells)
        for dirs,v in cells:
            arr=data[dirs,v]
            for k in range(z+1):
                f=1 if z==0 else int(k==z) if z in (2,3) else a[0]*comb(k,3)+a[1]*(k==6)+a[2]*(k<=2)
                arr[k]+=w*f
    bys={}
    for x in V:
        table=[degree[m.bit_count()] for m in range(256)]
        for (D,v),discount in data.items():
            if x&~D==v:
                scores=[discount[k] for k in range(9)]
                table=[score+scores[(D&m).bit_count()] for m,score in enumerate(table)]
        bys[x]=table
    return rhs,bys
def exclusions(row,marks):
    rhs,bys=cost_table(row)
    permitted={x:[m for m in range(256) if (m==255 if x in ROOT else m.bit_count() in (5,6))
                   and not any(blocked(x,m,r,255) for r in ROOT)] for x in V}
    best={x:max(bys[x][m] for m in vec) for x,vec in permitted.items()}
    base=sum(best.values())
    # Only the six opposite even corners of the chosen pairs need new restrictions.
    alternate={(x,D):max([bys[x][m] for m in permitted[x] if m&D!=D],default=-10**12)
               for x in V for D in range(256) if D.bit_count()==2}
    eliminated={}
    for x,m in marks:
        val=base-best[x]+bys[x][m]
        for i,j in combinations([1<<k for k in range(8) if m>>k&1],2):
            D=i+j;v=x^D;val+=alternate[v,D]-best[v]
        if rhs>val:eliminated[x,m]=rhs-val
    assert eliminated[tuple(row['mark'])]==row['gap'],(row['mark'],eliminated.get(tuple(row['mark'])),row['gap'])
    return eliminated
def run():
    marks=stages();seen=set();orbs=[]
    for x,m in sorted(marks):
        if (x,m) in seen:continue
        orb={(p[x]^t,p[m]) for t,p in G};assert orb<=marks.keys()
        seen|=orb;orbs.append(((x,m),orb))
    assert len(orbs)==28 and len(seen)==735
    united=set();rows=[]
    for f in sorted(HERE.glob('dual-*.json'),key=lambda f:int(f.stem.split('-')[-1])):
        row=json.loads(f.read_bytes());ex=exclusions(row,marks)
        ids=[j for j,(v,orb) in enumerate(orbs) if not orb.isdisjoint(ex)]
        for j in ids:united.update(orbs[j][1])
        rows.append(dict(id=int(f.stem.split('-')[-1]),labels=len(ex),orbits=ids,gap=row['gap'],
                    sha=hashlib.sha256(f.read_bytes()).hexdigest()))
    other=[(i,v,len(z)) for i,(v,z) in enumerate(orbs) if z.isdisjoint(united)]
    return dict(roots=ROOT,marked=735,orbits=28,excluded=len(united),survive=other,checks=rows)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--record',action='store_true');args=a.parse_args();t=time.process_time()
    val=json.loads(json.dumps(run()));dt=round(time.process_time()-t,4);f=HERE/'checked.json'
    if args.record:f.write_text(json.dumps(dict(checked=val,cpu_s=dt),indent=1)+'\n')
    else:assert val==json.loads(f.read_bytes())['checked']
    print(val['excluded'],val['survive'],dt)
