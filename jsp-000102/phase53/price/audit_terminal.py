"""Reconstruct the actual physical four-face scores and rescan every 14-bit mask using exact prices."""
import argparse,hashlib,json,resource,sys,time
from fractions import Fraction as Q
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from zipfile import ZipFile
HERE=Path(__file__).resolve().parent;J=HERE.parents[1]
sys.path.insert(0,str(J/'phase9/upper/.deps'))
def load(path,name):
    spec=spec_from_file_location(name,path);mod=module_from_spec(spec);spec.loader.exec_module(mod);return mod
def read(path):return json.loads(path.read_bytes())
def checked(path):return read(path)['checked']

def price_from_frontiers(A):
    near_missing=84-(8*7//2-1)
    S=524802648499736;N=4770109643063136;out={}
    B=Q(read(J/'phase50/high/witness.json')['multiplier'])
    old=checked(J/'phase50/high/terminal.json')['extra_per_high_seven']
    for row in read(HERE/'joint.json'):
        h=row['word'];assert h not in out
        dom={k['lateral_at_least']:k['eligible'] for k in row['frontier']}
        assert len(dom)==len(row['frontier']) and sorted(dom)==list(range(len(dom)))
        v=[dom[s] for s in range(len(dom))];assert v==sorted(v,reverse=True)
        single=2*(S-A)*max(near_missing,84-v[0])+2*(N-14*A)+Q(7,8)*B
        ordinary=min(2*(S-A)*(84-e)/min(2+s,4) for s,e in dom.items())
        out[h]=min(single,ordinary)/14
        assert out[h]>=Q(old[h])
    assert set(out)==set(old) and len(out)==10
    return out

def audit(path):
    target=checked(path);extra={h:Q(q) for h,q in target['extra_per_high_seven'].items()}
    old=checked(J/'phase48/high/transfer.json');w=read(J/'phase48/high/witness.json')
    A=Q(w['A']);G=Q(checked(J/'phase50/high/checked.json')['G']);tau=Q(checked(J/'phase45/high/transfer.json')['old_slope']);K=Q(read(J/'phase19/stability/final.json')['K'])
    assert A>0 and G>0 and K>0 and tau>0 and min(extra.values())>=0
    if path.parent==HERE:assert price_from_frontiers(A)==extra
    z=J/'phase11/latest/.cache/asymptotic-certificate.zip'
    with ZipFile(z) as archive:
        author=json.loads(archive.read('transfer.json'));slope=int(json.loads(archive.read('local.json'))['slope'])
    floor=int(author['floor_used']);high=sorted((h,int(s)-floor,Q(author['penalties'][h])) for h,s in author['scores'].items() if int(s)>floor)
    hot=[r for r in high if 100*r[1]>=99*r[2]];cold=[r for r in high if r not in hot]
    assert len(hot)==10 and len(high)==192 and set(extra)=={h for h,_,_ in hot}
    scorer=load(J/'phase45/high/independent.py','stage53_endpoint_scores')
    compat=load(J/'phase46/high/charts.py','stage53_eligibility').get(hot)[0]
    traces,_=scorer.traces();edges=[(x,x^(1<<i)) for i in range(7) for x in range(128) if not x>>i&1]
    cells=[]
    for face in traces:
        verts={v for e in face for v in edges[e]}
        cells.append({2*i+b for i in range(7) for b in (0,1) if all((v>>i&1)==b for v in verts)})
    words=[[sum(((int(h,16)>>k)&1)<<i for i,k in enumerate(face)) for face in traces] for h,_,_ in hot]
    values=scorer.score4(sorted({m for group in words for m in group}));assert len(values)==878
    best=max(Q(g)/(tau*p) for _,g,p in cold);tested=allowed=0;ties=[];hotstats=[]
    for (h,g,p),local,adj in zip(hot,words,compat,strict=True):
        weights=[Q(w['weights'][h+'-'+str(j)]) for j in range(14)]
        sq=[sum(values[m] for m,faceset in zip(local,cells) if j in faceset)-(1<<39)*A for j in range(14)]
        assert min(sq)>=0
        constant=K*sum(2*v*f for v,f in zip(weights,sq))/4200
        debits=[K*v*v*f/4200 for v,f in zip(weights,sq)];delta=K*Q(1<<40,600)*extra[h]
        row_best=0;size=0
        for mask in range(1<<14):
            tested+=1
            if any((mask&(1<<j)) and mask&~(adj[j]|(1<<j)) for j in range(14)):continue
            denom=tau*p+constant+delta-sum(debits[j] for j in range(14) if mask&(1<<j));assert denom>0
            r=Q(g)/denom;allowed+=1;size+=1;row_best=max(row_best,r)
            if r>best:best=r;ties=[]
            if r==best:ties.append([h,mask])
        hotstats.append([h,size,str(row_best)])
    fp=read(J/'phase18/final/final.json');C=Q(fp['total_C'])-Q(fp['seven_C'])+G*Q(1<<40,600);M=Q(fp['total_M'])
    I=Q(read(J/'phase11/latest/.cache/asymptotic/delta.json')['inter'],32*(1<<46));base=read(J/'phase11/transfer/optimized/replay.json');vol=Q(base['vol'])/int(base['denominator']);D=1680*(1<<46)
    den=D+best*(K*M-tau*slope)+(1-best)*12*D*vol*int(base['slope'])
    assert den>0 and 0<=best<=1 and (tested,allowed)==(163840,268)
    upper=(floor+best*(tau*I-K*C)-(1-best)*D*vol*int(base['intercept']))/den
    assert best==Q(target['rho']) and upper==Q(target['upper'])
    if 'upward18' in target:assert -((-upper.numerator*10**18)//upper.denominator)==target['upward18']
    return dict(frontier_prices=len(extra) if path.parent==HERE else 0,G=str(G),rho=str(best),upper=str(upper),denominator_positive=den>0,permitted=allowed,possible=tested,physical_q4=len(values),nonhot=len(cold),per_type=hotstats,attaining_hot=ties,upstream_sha=hashlib.sha256(z.read_bytes()).hexdigest())
if __name__=='__main__':
    x=argparse.ArgumentParser();x.add_argument('--record',action='store_true');x.add_argument('--baseline',action='store_true');a=x.parse_args()
    st=time.monotonic();folder=J/'phase50/high' if a.baseline else HERE
    r=audit(folder/'terminal.json');u=resource.getrusage(resource.RUSAGE_CHILDREN);cost=dict(cpu_s=round(time.process_time()+sum(u[:2]),3),wall_s=round(time.monotonic()-st,3),peak_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,u.ru_maxrss))
    if not a.baseline:
        f=HERE/'terminal-audit.json'
        if a.record:f.write_text(json.dumps(dict(checked=r,cost=cost),indent=1)+'\n')
        else:assert read(f)['checked']==r
    print(r['physical_q4'],r['possible'],r['permitted'],r['upper'],cost)
