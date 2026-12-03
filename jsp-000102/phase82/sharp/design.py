"""Optimize the weight of Hamming-code copies of a five-edit sharp example."""
from pathlib import Path
import itertools as I,json,sys
D=Path(__file__).resolve().parent
def addr(x,i):return 8*(x&~(1<<i))+i
H={8*x+(x^y).bit_length()-1 for x,y in json.loads((D.parents[2]/'verification/q8_odd_square_682.json').read_bytes())['edges']}
def pattern(a):
    E={}
    for x in range(256):
        for i in range(8):
            if x>>i&1:continue
            E[addr(x,i)]=[set((addr(x,i),addr(x^(1<<j),i),addr(x,j),addr(x^(1<<i),j)))for j in range(8) if j!=i]
    U=set(range(8))-{a}
    best={}
    for r in range(128):
        x=r+(r>>a<<a)
        for p in I.combinations(sorted(U),2):
            for q in I.combinations(sorted(U-set(p)),2):
                w={addr(x,a),*(addr(x,i)for i in p),*(addr(x^(1<<a),i) for i in q)}
                delta=5-2*len(w&H)
                if delta<=best.get(r,(-9,))[0]:continue
                if any(not (f-(H^w)) for e in w-H for f in E[e]):continue
                best[r]=(delta,x,sorted(w))
    return best
def codes():
    seen=set()
    for p in I.permutations(range(1,8)):
        # GL(3,2) normalizes the first two columns and then the first independent third.
        if p[:2]!=(1,2)or p[2]not in (3,4)or (p[2]==3 and p[3]!=4):continue
        b=[0]*128
        for i in range(1,128):b[i]=b[i&(i-1)]^p[(i&-i).bit_length()-1]
        for c in range(8):
            v=tuple(j for j in range(128)if b[j]==c)
            if v not in seen:yield p,c,v;seen.add(v)
if __name__=='__main__':
    from collections import Counter
    cs=list(codes())
    hist=[]
    for a in range(8):
        b=pattern(a);print(a,Counter(i[0]for i in b.values()),flush=True)
        for p,s,code in cs:
            if set(code)<=b.keys():
                arr=sorted((b[z]for z in code),reverse=True)
                hist.append((sum(t[0]for t in arr),a,p,s,arr))
    picked=max(hist);print(picked)
    f=D/'input.json'
    if '--record'in sys.argv:f.write_text(json.dumps(picked)+'\n')
    else:assert json.loads(f.read_bytes())==json.loads(json.dumps(picked))
