"""Classify all 40-point subsets of Q7 with three independent translation periods."""
from itertools import combinations, permutations
from collections import Counter
import argparse,gzip,json,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
X=range(128)
def transforms():
    moves=[]
    for p in permutations(range(7)):
        row=[0]*128
        for x in range(1,128):
            bit=x&-x;row[x]=row[x^bit]|1<<p[bit.bit_length()-1]
        moves.append(bytes(row))
    return moves
def spaces():
    # The least element outside each intermediate span is the canonical next basis vector.
    result=[]
    for a in range(1,128):
        for b in range(a+1,128):
            if b^a<b:continue
            h=(0,a,b,a^b)
            for c in range(b+1,128):
                cos=tuple(c^j for j in h)
                if c in h or min(cos)!=c:continue
                result.append(tuple(sorted((*h,*cos))))
    assert len(result)==11811 and len(set(result))==11811
    return set(result)
def groups(moves):
    todo=spaces();out=[]
    while todo:
        base=min(todo)
        classes={};st=[]
        for perm in moves:
            image=tuple(sorted(perm[x] for x in base))
            classes[image]=1
            if image==base:st.append(perm)
        assert set(classes)<=todo and len(classes)*len(st)==5040
        todo-=classes.keys()
        out.append((base,len(classes),st))
    return out
def split(h):
    ids={};reps=[];blocks=[]
    for x in X:
        if x in ids:continue
        c=[x^v for v in h];b=len(reps);reps.append(x);blocks.append(sum(1<<y for y in c))
        ids.update({y:b for y in c})
    return ids,reps,blocks
def generate():
    moves=transforms();charts=[];stats=[]
    for h,orbit,st in groups(moves):
        ids,reps,blocks=split(h)
        perms={bytes(ids[t[x]^s] for x in reps) for t in st for s in reps}
        waiting=set(combinations(range(16),5));start=len(charts)
        while waiting:
            a=min(waiting)
            orbitq={tuple(sorted(p[k] for k in a)) for p in perms}
            assert orbitq<=waiting
            waiting-=orbitq
            charts.append((sum(blocks[i] for i in a),orbit*len(orbitq),list(h),list(a)))
        stats.append((list(h),orbit,len(charts)-start))
    assert sum(w for m,w,h,a in charts)==11811*4368
    return {"groups":stats,"charts":[[hex(m),w,h,a] for m,w,h,a in charts]}
def main():
    args=argparse.ArgumentParser();args.add_argument("--record",action="store_true");opt=args.parse_args()
    start=time.process_time();report=generate();file=HERE/"periods.json.gz";data=json.dumps(report,separators=(",",":")).encode()
    if opt.record:file.write_bytes(gzip.compress(data,mtime=0))
    else:assert gzip.decompress(file.read_bytes())==data
    print(len(report["groups"]),len(report["charts"]),sum(x[1] for x in report["charts"]),round(time.process_time()-start,3),flush=True)
if __name__=="__main__":main()
