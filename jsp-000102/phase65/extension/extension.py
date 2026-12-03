"""An unrestricted fixed-layer physical formula. Variables 1..64 mark far heavy holes."""
from scout import D,F,L,roots,caps
from pathlib import Path
import argparse,hashlib,json,sys,time,resource
from functools import cache
from itertools import combinations
from pysat.card import CardEnc,EncType,ITotalizer
from pysat.solvers import Glucose4

def reduced(x,k):return (x%(1<<k))|((x>>(k+1))<<k)
def edge(i,x,k):
    if k==7:return 449+x
    if x<128:return bool(roots[i][k]>>reduced(x,k)&1)
    if k==6:return -(1+x%64)
    return 65+k*64+reduced(x%128,k)

def build(i,cross=85,link=True,allcaps=False):
    clauses=[];top=576
    def exact(lits,k):
        nonlocal top
        c=CardEnc.equals(lits,k,top_id=top,encoding=EncType.totalizer)
        top=max(top,c.nv);clauses.extend(c.clauses)
    exact(list(range(1,65)),14)
    for k,target in enumerate((43,43,43,39,39,39,cross)):
        base=65+64*k;exact(list(range(base,base+(128 if k==6 else 64))),target)
    for k,j in combinations(range(8),2):
        for x in range(256):
            if x&((1<<k)|(1<<j)):continue
            row=[edge(i,x,k),edge(i,x,j),edge(i,x^(1<<j),k),edge(i,x^(1<<k),j)]
            if not any(a is False for a in row):clauses.append([-a for a in row if a is not True])
    def emit_cell(w,where,mp):
        nonlocal top
        upper=caps[w]
        # A cell contributes its opposite light edges and its joining edges.
        with ITotalizer(lits=[65+e for e in mp],ubound=max(upper),top_id=top) as t:
            top=t.top_id;clauses.extend(t.cnf.clauses);rhs=list(t.rhs)
        for n in sorted(set(upper)):
            for h,u in enumerate(upper):
                if u!=n:continue
                if any(upper[h|(1<<j)]==n for j in range(8) if not h>>j&1):continue
                # All submasks of h have price <=n by certified monotonicity.
                clauses.append([1+where[j] for j in range(8) if not h>>j&1]+[-rhs[n]])
    if link:
        charts=L.chart(roots[i])
        for q in range(20 if allcaps else 1):
            for w,p,where,mp in charts[q]:emit_cell(w,where,mp)
    return top,clauses
def dimacs(n,clauses):
    return (f'p cnf {n} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)).encode()
def elist(i,model):
    pos={v for v in model if v>0}
    def holds(v):return v if type(v) is bool else v in pos if v>0 else -v not in pos
    return [[x,x^(1<<k)] for k in range(8) for x in range(256) if not x&(1<<k) and holds(edge(i,x,k))]
def audit_edges(edges):
    es={tuple(e) for e in edges};assert len(es)==len(edges)
    f=[0]*5;ns=[0]*8
    for x,y in es:
        assert 0<=x<y<256 and (y^x).bit_count()==1
        ns[(x^y).bit_length()-1]+=1
    for j,k in combinations(range(8),2):
        for x in range(256):
            if x&(1<<j|1<<k):continue
            y=x|1<<j;z=x|1<<k;w=y|z
            f[sum(t in es for t in ((x,y),(x,z),(y,w),(z,w)))]+=1
    assert sum(f)==1792
    return ns,f
def run(record):
    st=time.process_time();rows=[];controls=[]
    for i in range(20):
        nv,cs=build(i);raw=dimacs(nv,cs);r=[i,nv,len(cs),hashlib.sha256(raw).hexdigest(),len(raw)]
        rows.append(r)
        for name,u,cross in [('target',650 if i in (0,17) else 220,85),('positive',None,64)]:
            if u is None:
                # All 64 even positions form an independent joining set for every physical partner.
                upper=read_pool(i)|{449+x for x in range(128) if x.bit_count()%2==0}
                n,a=build(i,cross);fixed=[v if v in upper else -v for v in range(1,577)]
                with Glucose4(bootstrap_with=a) as sol:assert sol.solve(assumptions=fixed)
                ns,faces=audit_edges(elist(i,upper));assert ns==[85]*6+[88,64] and faces[4]==0
                # Two selected joins at the ends of a common near/far edge create a square.
                bad=next((x,k) for x in range(128) for k in range(7) if not x>>k&1 and edge(i,x,k) is True and
                         ((edge(i,x+128,k) in upper) if edge(i,x+128,k)>0 else -edge(i,x+128,k) not in upper))
                x,k=bad;fi=upper|{449+x,449+(x^(1<<k))}
                fi.remove(next(v for v in sorted(upper) if v>=449 and v not in (449+x,449+(x^(1<<k)))))
                assert len(fi)==len(upper) and audit_edges(elist(i,fi))[1][4]>0
                n,neg=build(i,64);asgn=[v if v in fi else -v for v in range(1,577)]
                with Glucose4(bootstrap_with=neg) as sol:assert not sol.solve(assumptions=asgn)
                controls.append([i,ns,faces,bad])
            else:
                with Glucose4(bootstrap_with=cs) as sol:
                    sol.conf_budget(u);ans=sol.solve_limited()
                    if ans:
                        es=elist(i,sol.get_model());ns,f=audit_edges(es);assert ns==[85]*6+[88,85] and f[4]==0
                        (D/f'683-root{i}.json').write_text(json.dumps(es));raise RuntimeError('physical 683')
                    assert ans is None;r.extend([u,sol.accum_stats()['conflicts'],'UNKNOWN'])
    checked={'formulas':rows,'controls':controls}
    return store('physical',checked,st,record)
def read_pool(i):
    pairs=[tuple(map(int,row.split())) for row in (F/'extend302/partner296.edges').read_text().splitlines() if row.strip()]
    words=[0]*7
    for x,y in pairs:
        k=(x^y).bit_length()-1;words[k]|=1<<reduced(min(x,y),k)
    assert [w.bit_count() for w in words]==[43,43,43,39,39,39,50]
    return {1+x for x in range(64) if not words[6]>>x&1}|{65+64*k+x for k in range(6) for x in range(64) if words[k]>>x&1}
def store(name,checked,st,save):
    cost={'cpu_s':round(time.process_time()-st,4),'peak_KiB':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    data=json.loads(json.dumps(checked));p=D/(name+'.json')
    if save:p.write_text(json.dumps(dict(checked=data,cost=cost),indent=1)+'\n')
    else:assert json.loads(p.read_bytes())['checked']==data
    print(name,cost,flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');ap.add_argument('--root',type=int);ap.add_argument('--cnf',type=Path);ap.add_argument('--all-caps',action='store_true')
    a=ap.parse_args()
    if a.cnf is None:run(a.record)
    else:
        if a.root is None or not 0<=a.root<20:ap.error('--cnf requires --root 0..19')
        a.cnf.write_bytes(dimacs(*build(a.root,allcaps=a.all_caps)))
