from spec import *
import hashlib
def order(s):
    h,*w=map(int,s.split());q=w[-6:]
    p=sorted(range(5),key=lambda k:q[k])+[5]
    if p==list(range(6)):return [h]+w
    def image(x):return sum((x>>j&1)<<k for k,j in enumerate(p))
    def bit(x,j):return x%(1<<j)+((x>>(j+1))<<j)
    g=[sum(1<<image(i)for i in range(64)if h>>i&1)]
    for side in range(2):
        for k,j in enumerate(p):
            g.append(sum(1<<bit(image(x),k)for x in range(64)if not(x>>j&1) and w[side*6+j]>>bit(x,j)&1))
    return g+[q[j]for j in p]
def run(src,d):
    key=json.load(gzip.open(D.parent/'min37/index.json.gz'))['checked']
    assert hashlib.sha256(src.read_bytes()).hexdigest()==key['cover']
    chosen={int(s.split()[1]) for s in key['rows'] if s.startswith('R ')}
    groups=collections.defaultdict(list)
    for i,s in enumerate(src.open()):
        if i in chosen:
            w=order(s);groups[tuple(85-x for x in w[-6:])].append(w)
    assert sum(map(len,groups.values()))==19867
    for i,(req,rows) in enumerate(sorted(groups.items(),key=lambda r:len(r[1]))):
        with (d/str(i)).open('w')as f:
            print(*req,file=f)
            for r in rows:print(*r,file=f)
        print(i,req,len(rows))
    for k in [131,132]:
        with (d/str(k)).open('w')as f:
            for r in far(k):print(*r[:7],file=f)
if __name__=='__main__':run(*map(Path,sys.argv[1:]))
