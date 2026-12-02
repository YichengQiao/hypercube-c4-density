"""All relative cube alignments after one exact two-edge trade in either of 36 source classes."""
from trade import *
from pair import word,act,join
from find import role,save,raw_edges,square_hist
import hashlib,time,os,resource,tempfile,subprocess,sys

def main(record):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});start=time.monotonic()
    K,ps=read();seeds=sorted({v for i,j,m,*_ in ps if m==52 for v in (i,j)})
    graphs=[];provenance=[]
    for seed in seeds:
        H=K[seed];sg=role(H)
        for a,b in [([],[])]+neighbors(H):
            G=(H-{ES[v] for v in a})|{ES[v] for v in b}
            r=role(G)
            assert r[:3]==sg[:3] and r[4]==sg[4] and r[3][:6]==sg[3][:6]
            assert square_hist(G,7)[4]==0
            graphs.append(G);provenance.append([seed,a,b])
    lines=[str(len(graphs))]
    for g in graphs:
        h,d,normal,*_=role(g)
        labels=[2 if i==h else int(i in normal) for i in range(7)]
        lines.append(' '.join(map(str,[len(g),*labels,*word(g)])))
    with tempfile.TemporaryDirectory() as t:
        exe=Path(t)/'trade'
        subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',str(P/'pair.cpp'),'-o',exe],check=True)
        full=subprocess.check_output([exe],input=('\n'.join(lines)+'\n').encode())
    charts=[];best={};hist=Counter()
    for row in full.splitlines():
        c,*ss=row.split();r=list(map(int,ss))
        if c==b'C':
            e,index,t,*p=r
            charts.append(act(graphs[index],t,p))
        if c==b'P':
            i,j,n,t,*p=r;sector=len(charts[i]);hist[sector,n]+=1
            if sector not in best or n<best[sector][2]:best[sector]=r
    w=[]
    for e,(i,j,n,t,*p) in sorted(best.items()):
        L=charts[i];U=act(charts[j],t,p);graph,m=join(L,U)
        assert m==n and square_hist(graph,8)[4]==0
        sp=[sum(x^y==1<<d for x,y in graph) for d in range(8)]
        assert sp[:7]==[85]*6+[88]
        name=f'trade-{e}-{598-e}.edges';save(name,raw_edges(graph),record)
        w.append([name,len(graph),sp,square_hist(graph,8)])
        if len(graph)>=683:print('FOUND',name,flush=True)
    data=dict(seeds=seeds,total_labelled=len(graphs),classes=sorted(Counter(map(len,charts)).items()),pairs=sum(hist.values()),
              placements=4608*sum(hist.values()),hist=[[e,n,m] for (e,n),m in sorted(hist.items())],winners=w,
              provenance=provenance,sha256=hashlib.sha256(full).hexdigest())
    data=json.loads(json.dumps(data));u=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),wall=round(time.monotonic()-start,3),
              peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    if record:(P/'trade.json').write_text(json.dumps({'checked':data,'cost':cost},separators=(',',':'))+'\n')
    else:assert json.loads((P/'trade.json').read_bytes())['checked']==data
    print(data['classes'],data['placements'],w,cost,flush=True)
if __name__=='__main__':main('--record' in sys.argv)
