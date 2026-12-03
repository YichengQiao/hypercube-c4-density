"""Verify a 679-edge graph with exact one-sided deletion distance at least 3 on every cut."""
from pathlib import Path
import sys,time
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"distance"))
from control import seed,LONE,es,faces,edge,cycles,solve,hashlib,json

def main():
    t=time.process_time()
    start=seed()
    add={(5,37),(48,52),(37,53)}
    remove={(48,50),(37,39),(48,49),(36,52),(4,5),(37,101)}
    graph=start-remove|add
    base=start-{LONE}|{(37,165)}
    fs=HERE/'outside.edges'
    receipt=HERE/'positive.json'
    if '--record' in sys.argv:
        fs.write_bytes(''.join(f'{x} {y}\n'for x,y in sorted(graph)).encode())
    pairs=[tuple(map(int,l.split()))for l in fs.read_text().splitlines()]
    assert len(pairs)==len(graph)==679 and set(pairs)==graph and graph.issubset(es)
    assert not any(s<=graph for _,s in faces)
    out=[]
    for k in range(8):
        star=(k==0 or k==3)
        ref=base^{e for e in es if 37 in e} if star else base
        assert all(len(ref&s)%2 for _,s in faces)
        paths=cycles(graph,ref,k);assert len(paths)>=3
        used=set()
        for p in paths:
            assert len(set(p))==len(p)
            walk={edge(a,b)for a,b in zip(p,p[1:]+p[:1])}
            assert len(walk)==len(p)and walk<=graph and not walk&used
            assert not any(x^y==1<<k for x,y in walk)
            assert len(walk-ref)%2
            used|=walk
        inside={u for u in graph if u[0]^u[1]!=1<<k}
        assert solve(inside,8)is None
        assert len(inside-ref)==len(paths)
        out.append(paths)
    v=dict(sha256=hashlib.sha256(bytes(a for p in sorted(pairs)for a in p)).hexdigest(),
           edges=len(graph),even=sum(len(f&graph)%2==0 for _,f in faces),
           distances=list(map(len,out)),cycles=out)
    obj=dict(checked=v,cpu_s=time.process_time()-t)
    if '--record'in sys.argv:receipt.write_text(json.dumps(obj,indent=2)+'\n')
    assert json.loads(receipt.read_text())["checked"]==v
    print(v['edges'],v['even'],v['distances'],v['sha256'],obj['cpu_s'])
if __name__=='__main__':main()
