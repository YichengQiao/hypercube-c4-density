"""Concentrate the four-face price on facets of the ten critical seven-face types."""
from collections import defaultdict
from decimal import Decimal,localcontext
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import argparse,json,subprocess,sys,time,resource
H=Path(__file__).resolve().parent;J=H.parents[1]
read=lambda p:json.loads(p.read_bytes())
sys.path.insert(0,str(J/'phase45/high'))
from cap import views
from oracle import run as price4

def ticket_info():
    src=read(J/'phase45/high/catalog.json')
    active=sorted([(h,x,Q(a)) for h,x,a,_ in src if 100*x>=99*Q(a)])
    assert len(active)==10
    return active

def neighbors(active):
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'cliques'
        subprocess.run(['g++','-O2','-std=c++20',H/'cliques.cpp','-o',exe],check=True)
        txt=[str(len(active))]
        for h,_,_ in active:
            txt.append(' '.join(str((int(h,16)>>(64*i))%(1<<64)) for i in range(7)))
        raw=subprocess.check_output([exe],input='\n'.join(txt),text=True)
    return [list(map(int,s.split())) for s in raw.splitlines()]

def lookup(active,alternative=False):
    v=views()
    normal=[]
    for axes in combinations(range(7),4):
        other=[a for a in range(7) if a not in axes]
        for side in range(8):
            normal.append(sum(1<<(2*a+((side>>j)&1)) for j,a in enumerate(other)))
    assert len(set(normal))==len(v)==280
    masks=[[sum(((int(h,16)>>p)&1)<<j for j,p in enumerate(row)) for row in v] for h,_,_ in active]
    values=price4(sorted({x for line in masks for x in line}))
    return normal,[[values[g] for g in line] for line in masks]

def charts(active,nr,normal,raw):
    data=[];U=1<<40;cap=80000000000000
    for (h,ex,a),graph,line in zip(active,nr,raw,strict=True):
        choices=[]
        for k in range(5):
            for v in combinations(range(14),k):
                if any(not graph[i]&(1<<j) for i,j in combinations(v,2)):continue
                assert k<=3
                pos=sum(1<<q for q in v)
                ns=len({q//2 for q in v});d=k-ns;s=ns-d
                mult=[12//(1+(pos&n).bit_count()) for n in normal]
                # Credits in units K/(5*280)*1/3 after the Q8 burden 4/h.
                gross=sum(x*m for x,m in zip(line,mult))
                retained=sum(min(cap,x//U)*U*m for x,m in zip(line,mult))
                choices.append((s,d,gross,retained,pos))
        data.append(choices)
    return data

def solve(active,all_rows,theta,full=False):
    upper=read(J/'phase45/high/transfer.json')['checked']
    B=upper['B'];D=upper['D'];t=Q(upper['old_slope'])
    # For theta=1 phase44 retained the entire old clipped price.
    core=read(J/'phase19/stability/final.json');K=Q(core['K'])
    D0=Q(upper['unused_slope_denominator']);I0=Q(upper['unused_slope_intercept'])
    if full:
        assert theta==1
        base_d=Q(upper['old_denominator']);base_num=base_d*Q(upper['previous'])
    else:
        with ZipFile(J/'phase11/latest/.cache/asymptotic-certificate.zip') as z:
            s=json.loads(z.read('local.json'))['slope']
        I=Q(read(J/'phase11/latest/.cache/asymptotic/delta.json')['inter'],32*2**46)
        mean=Q(core['expectation_floor_W7'])
        baseline=Q(core['total_C'])-(1-theta)*Q(2**40,8400)*mean
        base_d=D-t*s+K*Q(core['total_M'])
        base_num=B+t*I-K*baseline
    by=defaultdict(list)
    for (h,ex,a),rows in zip(active,all_rows,strict=True):
        for single,double,raw,cap,pos in rows:
            c=K*(raw-theta*cap)/4200
            by[single,double].append((ex,t*a+c,h,pos))
    def maximum(parts):
        slope=Q(1)
        for _ in range(20):
            w=[(n,max(by[tag],key=lambda r:r[0]-slope*r[1])) for n,tag in parts]
            x=sum(n*r[0] for n,r in w)/sum(n*r[1] for n,r in w)
            if x==slope:return x,[(n,r[2],r[3]) for n,r in w]
            slope=x
        raise AssertionError('ratio iteration failed')
    rates=[]
    for k in range(1,5):
        for ds in range(k//2+1):
            ss=k-2*ds;parts=[]
            if ss:parts.append((ss,(ss-1,ds)))
            if ds:parts.append((2*ds,(ss,ds-1)))
            if all(tag in by for n,tag in parts):
                r,w=maximum(parts);rates.append((r,ss,ds,w))
    rho,ss,ds,w=max(rates)
    # High but noncritical rows individually have ex/A below this coefficient.
    assert all(ex<=rho*t*Q(a) for h,ex,a,_ in read(J/'phase45/high/catalog.json') if h not in {v[0] for v in active})
    assert 0<rho<1 and base_d>0 and D0>0
    u=((1-rho)*I0+rho*base_num)/((1-rho)*D0+rho*base_d)
    return dict(theta=str(theta),upper=str(u),rho=str(rho),pattern=[ss,ds],choices=w,
                strata=[[ss,ds,str(rr)] for rr,ss,ds,_ in rates])

def decimal(x):
    with localcontext() as ctx:
        ctx.prec=60
        return str(Decimal(x.numerator)/x.denominator)
def compute():
    a=ticket_info();nr=neighbors(a);v,r=lookup(a);rows=charts(a,nr,v,r)
    trials=[solve(a,rows,Q(z,4)) for z in range(5)]+[solve(a,rows,Q(1),True)]
    best=min(trials,key=lambda record:Q(record['upper']))
    q=Q(best['upper']);prior=Q(read(J/'phase45/high/transfer.json')['checked']['upper'])
    assert q<prior
    return dict(upper=str(q),decimal=decimal(q),up18=-((-q.numerator*10**18)//q.denominator),
                gain=decimal(prior-q),trials=trials,recipient_counts=[len(x) for x in rows],
                patterns=[[h,n] for (h,_,_),n in zip(a,nr)])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    st=time.process_time();wall=time.monotonic();ans=compute()
    cost=dict(cpu_s=round(time.process_time()-st+sum(resource.getrusage(resource.RUSAGE_CHILDREN)[:2]),3),wall_s=round(time.monotonic()-wall,3),
              peak_rss_kib=max(resource.getrusage(q).ru_maxrss for q in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    if args.record:(H/'overlap.json').write_text(json.dumps(dict(checked=ans,cost=cost),indent=1)+'\n')
    else:assert read(H/'overlap.json')['checked']==json.loads(json.dumps(ans))
    print(ans['decimal'],ans['gain'],cost)
    for q in ans['trials']:print(q['theta'],decimal(Q(q['upper'])),q['pattern'])
