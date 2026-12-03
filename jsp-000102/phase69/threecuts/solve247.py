"""Marked near-shore SAT on every requested physical chart with its directional and quadrant quotas."""
from geometry247 import D,generate,queries,table
import argparse,collections,gzip,hashlib,itertools,json,resource,subprocess,sys,tempfile,time
from functools import lru_cache
from pathlib import Path

J=D.parents[1];sys.path.insert(0,str(J/'phase68/next12'))
from labelled import encode
def cpu():
    a=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+a.ru_stime+a.ru_utime

@lru_cache(None)
def canon(holes,coords):
    desired=tuple(sorted(coords));winner=None
    sites=[x+16*q for q,h in enumerate(holes) for x in range(16) if h>>x&1]
    for seq in itertools.permutations(range(4)):
        if tuple(coords[d] for d in seq)!=desired:continue
        points=[(x&48)|sum(((x>>d)&1)<<i for i,d in enumerate(seq)) for x in sites]
        for tr in range(16):
            w=sum(1<<(x^tr) for x in points)
            if winner is None or w<winner:winner=w
    return winner,desired

def domains():
    dom=generate();base=table(D/'base.json.gz')
    keep=json.loads((D/'geometry247.json').read_bytes())['checked']['parity_and_physical']
    Q=sorted({(k,c) for r in keep for _,k,c in queries(base[r])})
    assert len(keep)==109 and len(Q)==32
    registry={};ids=[];raw=[]
    for k,c in Q:
        found=set();count=0
        for ceil,H,coords in dom[k]:
            if any(x<y for x,y in zip(ceil,c,strict=True)):continue
            count+=1;u,v=canon(H,coords);rep=(u,v+tuple(k[4:]),c)
            # Exchange the two marked coordinates jointly on sites, quotas and costs.
            a,b=canon(tuple(H[q] for q in (0,2,1,3)),coords)
            other=(a,b+(k[5],k[4]),tuple(c[q] for q in (0,2,1,3,6,7,4,5)))
            found.add(min(rep,other))
        assert found
        group=[]
        for key in sorted(found):
            if key not in registry:registry[key]=len(registry)
            group.append(registry[key])
        ids.append(group);raw.append(count)
    need={str(r):[Q.index((k,c)) for _,k,c in queries(base[r])] for r in keep}
    return Q,ids,raw,need,list(registry)
if __name__=='__main__' and '--count' in sys.argv:
    start=cpu();_,ids,raw,need,reg=domains()
    print(sum(raw),'domains',len(reg),'distinct sheets',len({(h,d)for h,d,c in reg}),list(map(len,ids)),cpu()-start)

def physical(H,ds,c):
    # Use the prior physical six-direction edge CNF with only lower quotas.
    assert H.bit_count()==12 and sum(ds)==sum(c)==247
    n,cs=encode(H,ds)
    groups=[[] for _ in range(8)];bonds=[]
    for x in range(64):
        for i in range(6):
            y=x^(1<<i)
            if x>y:continue
            k=x//16 if i<4 else (4+(x>>5) if i==4 else 6+(x>>4&1))
            a=1+len(bonds);b=a+1
            bonds.extend(((x,y,k),(x+64,y+64,k)))
            if (H>>x|H>>y)&1:groups[k].extend((-a,-b))
            else:
                n+=1;cs.extend(([a,b,n],[-n,-a],[-n,-b]));groups[k].append(n)
    assert len(bonds)==384
    n+=1;true=n;cs.append([true])
    for literals,count in zip(groups,c,strict=True):
        limit=len(literals)-count
        assert 0<=limit<len(literals)
        # A[j] means that at least j losses have been seen. Truncate after limit+1.
        A=[true]+[-true]*(limit+1)
        for v in literals:
            B=[true]
            for j in range(1,limit+2):
                n+=1;B.append(n);q=A[j];r=A[j-1]
                # n iff q OR (r AND v).
                cs.extend(([-q,n],[-r,-v,n],[-n,q,r],[-n,q,v]))
            A=B
        cs.extend(([A[limit]],[-A[limit+1]]))
    return n,cs,bonds

def witness(H,ds,c,w):
    # Independent physical indexing and coordinate-square inventory.
    edges=[];bit=0
    for x in range(64):
        for q in range(6):
            if x>>q&1:continue
            for s in (0,64):
                if w>>bit&1:edges.append((x+s,x+s+(1<<q)))
                bit+=1
    assert bit==384
    edges.extend((x,x+64)for x in range(64)if not H>>x&1)
    g=set(edges);assert len(g)==len(edges)==299
    cnt=tuple(sum(a^b==1<<j for a,b in edges)for j in range(7));assert cnt==(*ds,52)
    tallies=tuple(sum(1 for a,b in edges if a//16%4==z and b-a<16)for z in range(4))
    tallies+=tuple(sum(1 for a,b in edges if b-a==v and a//(48-v)%2==q)for v in (16,32)for q in (0,1))
    assert tallies==tuple(c)
    checks=0
    for i,j in itertools.combinations(range(7),2):
        for x in range(128):
            a=x^(1<<i);b=x^(1<<j)
            if min(a,b)<x:continue
            z=a^(1<<j)
            assert not {(x,a),(x,b),(a,z),(b,z)}<=g
            checks+=1
    assert checks==672

def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--budget',type=int,default=5000);args=p.parse_args()
    if args.record:from pysat.solvers import Solver
    t=time.monotonic();ts=cpu()
    Q,ids,orig,need,reg=domains();certs=[]
    f=D/'proofs247.json.gz'
    stored=[] if args.record else json.loads(gzip.decompress(f.read_bytes()))['checked']['certificates']
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp);checker=root/'cc'
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',checker],capture_output=True,check=True)
        for i,(H,ds,c) in enumerate(reg):
            n,cs,_=physical(H,ds,c)
            text=('p cnf %d %d\n'%(n,len(cs))+''.join(' '.join(map(str,r))+' 0\n'for r in cs)).encode()
            if args.record:
                with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as solver:
                    solver.conf_budget(args.budget)
                    ans=solver.solve_limited();payload=''
                    if ans is False:payload='\n'.join(solver.get_proof())+'\n'
                    if ans is True:payload=hex(sum(1<<(b-1)for b in solver.get_model() if 0<b<=384))
            else:ans,payload=stored[i]['sat'],stored[i]['evidence']
            if ans is False:
                (root/'f').write_bytes(text);(root/'p').write_text(payload)
                result=subprocess.run([checker,'f','p','-C'],cwd=root,capture_output=True)
                assert result.returncode==0 and b's VERIFIED'in result.stdout
            elif ans is True:witness(H,ds,c,int(payload,16))
            certs.append(dict(id=i,holes=hex(H),directions=ds,groups=c,variables=n,clauses=len(cs),
                cnf_sha256=hashlib.sha256(text).hexdigest(),sat=ans,evidence=payload))
    tests=[]
    for group in ids:
        results=[certs[i]['sat'] for i in group]
        tests.append(True if True in results else (None if None in results else False))
    eligible=[int(r)for r,lst in need.items()if all(tests[q]is not False for q in lst)]
    data=dict(query_keys=Q,raw=orig,query_charts=ids,query_sat=tests,needed=need,remaining_ids=eligible,certificates=certs)
    data=json.loads(json.dumps(data))
    usage=dict(cpu=round(cpu()-ts,3),wall=round(time.monotonic()-t,3),max_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if args.record:f.write_bytes(gzip.compress(json.dumps(dict(checked=data,usage=usage),separators=(',',':')).encode(),mtime=0))
    else:assert data==json.loads(gzip.decompress(f.read_bytes()))['checked']
    print('chart outcomes',collections.Counter(r['sat']for r in certs),'query outcomes',collections.Counter(tests),
          'remaining',len(eligible),eligible,usage)
if __name__=='__main__' and '--count' not in sys.argv:main()


