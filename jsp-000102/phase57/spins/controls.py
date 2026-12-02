"""Read the physical cube from diagonals and test both the scores and concrete CNF extensions."""
from collections import Counter
from itertools import combinations,product
import gzip,hashlib,json,time,sys
from pathlib import Path
import physical as p

def edge(x,y):
    assert (x^y).bit_count()==1
    return 8*min(x,y)+(x^y).bit_length()-1
def physical_faces():
    res={}
    for x,y in combinations(range(256),2):
        if (x^y).bit_count()!=2:continue
        z=[x^(1<<i) for i in range(8) if (x^y)&(1<<i)]
        e=tuple(sorted(edge(v,w) for v in [x,y] for w in z))
        res[e]=True
    assert len(res)==1792
    return list(res)
def stats(G,faces,vertices=range(256)):
    z=o=f=0
    for b in faces:
        s=[v for v in b if v in G]
        z+=(not s);f+=len(s)==4
        o+=len(s)==2 and s[0]%8==s[1]%8
    ds=[sum(e in G for e in p.star(v)) for v in vertices]
    q=sum((d-5)*(d-6)//2 for d in ds)
    return {'edges':len(G),'empty':z,'opposite':o,'full':f,'q':q}
def sat(cl,vals):return all(any(vals[abs(l)]==(l>0) for l in c) for c in cl)
def control():
    faces=physical_faces();T=set(p.readrow(401))
    all_edges={edge(x,x^(1<<i)) for x in range(256) for i in range(8)};assert len(all_edges)==1024
    seed_path=p.PROJECT/'verification/q8_odd_square_682.json'
    H={edge(x,y) for x,y in json.loads(seed_path.read_bytes())['edges']}
    assert len(H)==682 and all(len(H&set(f))%2==1 for f in faces)
    G=H^T
    for v in (1,9,76,201):
        G^={edge(v,v^(1<<i)) for i in range(8)}
    Sy={f for f in faces if len(T&set(f))%2}
    assert {f for f in faces if len(G&set(f))%2==0}==Sy and len(Sy)==53
    U=G|T;g=stats(G,faces);u=stats(U,faces)
    assert g['edges']==659 and g['full']==0
    assert g['q']+g['opposite']+3*len(G)==2048+g['empty']
    assert u['empty']==0 and u['q']+u['opposite']+3*len(U)==2048+u['full']
    nodes=sorted({v for e in T for v in p.ep(e)})
    localG=stats(G,faces,nodes);localU=stats(U,faces,nodes)
    low,_=p.make(401,None,target=659,spins=False,roots_mode='endpoints')
    raw,_=p.make(401,None,target=683,spins=False,roots_mode='endpoints')
    assert sat(low.cl,low.extend_raw(G)) and not sat(raw.cl,raw.extend_raw(G))
    bad=None
    for v in range(256):
        graph=G^set(p.star(v))
        if any(len(graph&set(f))==4 for f in Sy):bad=(v,graph);break
    v,graph=bad
    assert {f for f in faces if len(graph&set(f))%2==0}==Sy
    assert not sat(low.cl,low.extend_raw(graph))
    witness=''.join(f'{e//8} {e//8 ^ (1<<(e%8))}\n' for e in sorted(G)).encode()
    out=p.HERE/'control659.edges'
    if '--record' in sys.argv:out.write_bytes(witness)
    assert out.read_bytes()==witness
    checks=0
    for ls in ([1,2,3,4],[-1,2,2,-3,-3,3,4,4],[2049,2049,-2049,1,-1,2,2,2,-4]):
        for b in range(-1,len(ls)+2):
            c=p.CNF(2049);c.cap(ls,b)
            for word in range(16):
                chosen={i for i in range(4) if word>>i&1};vals=c.extend_raw(chosen)
                expected=sum(vals[abs(l)]==(l>0) for l in ls)<=b
                assert expected==sat(c.cl,vals);checks+=1
    return {'graph':g,'union':u,'local_q_G':localG['q'],'local_q_U':localU['q'],
            'support_role':sum(1<<j for j,e in enumerate(p.readrow(401)) if e not in G),
            'even_square_count':len(Sy),'forced_full_negative_star':v,'negative_full_square_count':stats(graph,faces)['full'],
            'positive_edge_list_sha256':hashlib.sha256(witness).hexdigest(),'weighted_threshold_truth_tests':checks}
if __name__=='__main__':
    t=time.process_time();a=control();dst=p.HERE/'controls.json'
    if '--record' in sys.argv:dst.write_text(json.dumps({'checked':a,'cpu_s':time.process_time()-t},indent=1)+'\n')
    assert a==json.loads(dst.read_bytes())['checked'];print(a)
