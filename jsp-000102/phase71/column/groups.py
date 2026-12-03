"""Estimate the complete 51+249 frontier. This program solves no threshold cases."""
from prove import *
def domain(h):
    # Odd cardinality fixes the sign of every coordinate by majority.
    pts=[v for v in range(64)if h>>v&1]
    q=[sum(x>>i&1 for x in pts) for i in range(6)]
    t=sum(1<<j for j,u in enumerate(q) if u>6)
    pts=[x^t for x in pts]
    # A multiset of point weights inside each positive half is invariant under axis permutations.
    key=[tuple(sorted(x.bit_count()for x in pts if x>>i&1))for i in range(6)]
    blocks=[tuple(i for i in range(6) if key[i]==u)for u in sorted(set(key))]
    best,axes=None,None
    for combo in itertools.product(*(itertools.permutations(b)for b in blocks)):
        p=sum(combo,())
        m=sum(1<<sum((x>>j&1)<<d for d,j in enumerate(p))for x in pts)
        if best is None or best>m:best=m;axes=p
    return best,axes,t
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true')
    p.add_argument('--cached',action='store_true')
    opt=p.parse_args();t0=cpu()
    path=D/'charts-249.json.gz'
    if opt.cached:q=read(path)['checked']
    else:
        q=cases(249)
        if opt.record:path.write_bytes(gzip.compress(json.dumps(dict(checked=q,cpu_s=round(cpu()-t0,3)),separators=(',',':')).encode(),mtime=0))
        else:assert q==read(path)['checked']
    groups=collections.defaultdict(list)
    for i,r in enumerate(q):
        h,p,t=domain(int(r['h'],16))
        groups[hex(h)].append([i,''.join(map(str,p)),t])
    by=collections.Counter(len(v) for v in groups.values())
    sec=round(cpu()-t0,3)
    dest=D/'unmarked.json.gz'
    if opt.record:dest.write_bytes(gzip.compress(json.dumps(dict(checked=groups,cpu_s=sec,cached=opt.cached),separators=(',',':')).encode(),mtime=0))
    else:assert read(dest)['checked']==groups
    print(len(q),len(groups),sec,sorted(by.items()))
if __name__=='__main__':main()

