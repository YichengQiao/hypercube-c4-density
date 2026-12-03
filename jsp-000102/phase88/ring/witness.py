from pathlib import Path
import json,itertools,collections,sys
D=Path(__file__).resolve().parent
def edge(x,j):return (x&~(1<<j))*8+j
def face(x,i,j):return {edge(x,i),edge(x,j),edge(x^2**i,j),edge(x^2**j,i)}
def physical(S):
    return sorted([a//8,a//8+2**(a%8)]for a in S)
def run():
    H=set(json.loads((D/'probe.json').read_text())[1]['source'])
    J=range(1,5);K=range(5,8)
    M={0}|{edge(2**j+2**t,0)for j,t in itertools.product(J,K)if {edge(2**j,t),edge(2**j+1,t)}<=H}
    A={edge(2**j,0)for j in range(1,6)}
    assert len(M)==7 and M<=H and not A&H
    f=[face(x,i,j)for i in range(8)for j in range(i)for x in range(256)if not x&(2**i+2**j)]
    assert all(len(r&H)%2==1 for r in f)
    G=H-M|A
    assert len(G)==680 and all(len(r&G)<4 for r in f),[r for r in f if len(r&G)==4]
    sys.path.insert(0,str(D.parents[2]/'verification'))
    from verify import audit
    out={}
    for graph,size in ((G,680),(H,682)):
        import re
        name='original'if size==682 else'changed'
        saved=int(re.search(r'def '+name+r':Nat:=(\d+)',(D.parent/'Witness88.lean').read_text(encoding='utf8')).group(1))
        assert saved==sum(1<<v for v in graph)
        S=physical(graph);z=audit(dict(n=8,num_edges=size,edges=S),8,size)
        print(size,z)
        assert z['accepted']
        out[str(size)]=dict(edges=S,checked=z)
    out.update(additions=physical(A),deletions=physical(M))
    data=json.dumps(out,ensure_ascii=True).encode()
    out=json.loads(data)
    if '--record'in sys.argv:(D/'witness.json').write_bytes(data+b'\n')
    else:assert json.loads((D/'witness.json').read_bytes())==out
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    run()
