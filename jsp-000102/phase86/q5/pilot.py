"""Read-only comparison on the first 32 arrays. --record writes the receipt."""
import sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'phase85/q5'))
from local import *
import ledger,neighbors
from functools import reduce
from operator import and_
IDS=(21,22,35,36)
LIMIT=2000000

def chart(w):
 c=[tuple(sum((w>>(a*64+4*x+j)&1)<<x for x in range(16))for a in range(2,7))for j in range(4)]
 l=[sum((w>>(a*64+2*x+j)&1)<<x for x in range(32))for a in range(2)for j in range(2)]
 return c,l

def source():
 s=(A/'single.cpp').read_text().split('int main(int ac')[0]
 s+=(D/'alt.cpp').read_text().replace('#include "seal.inc"',(D/'seal.inc').read_text())
 def r(a,b):
    nonlocal s
    assert s.count(a)==1,a
    s=s.replace(a,b)
 r('int want=popcount(h)==3?41:39;','int want=36+2*popcount(h)-gap;')
 r('void lessChart','int gap;\nvoid lessChart')
 r('struct Case{int j,','struct Case{int allow,j,')
 r('int n;cin>>n;vector<Case>',"""Graph extra[4][4]; U links[4][4]={};
 for(int h=0;h<4;h++){
    for(auto &t:extra[h]){G f;for(auto &v:f)cin>>v;t=graph(f);}
    for(auto &l:links[h]){U w;cin>>w;for(int j=0;j<32;j++)if(w>>xx(j)&1)l|=1u<<j;}
 }
 int n;cin>>n;vector<Case>""")
 r('cin>>t.j;','cin>>t.allow>>t.j;')
 r('if(id==52)shift','shift')
 r('id==52?images[xx(l-k)]:graph(ops[l].apply(N))','images[xx(l-k)]')
 r('if(id==52&&gap==0)','if(gap==0)')
 r('long calls=0;', 'double setup=clock()*1./CLOCKS_PER_SEC; long calls=0;')
 r('auto complete=[&]()->bool{','int leaves=0,tests=0;\nauto complete=[&](const Graph *far,const U *link)->bool{')
 r('if(!rem)return ac==3 || complete();',"""if(!rem){
       ++leaves;assert(m==4);
       if(!complete(far,link))return false;
       if(!t.allow||count>limit)return true;
       for(int h=0;h<4;h++)if(t.allow>>h&1){
          ++tests;if(complete(extra[h],links[h]))return true;
       }
       return false;
    }""")
 r('<<m<<" "<<count', '<<leaves<<" "<<tests<<" "<<count')
 r('cerr<<"calls "<<calls<<endl;', 'cerr<<"time "<<setup<<" "<<clock()*1./CLOCKS_PER_SEC-setup<<endl;')
 return s.encode()

def main(d):
 t=cpu(); w=time.monotonic()
 for p,v in json.load(gzip.open(D/'tables.json.gz')).items():(d/p).write_text(v)
 m,L,eligible=ledger.calc(d)
 S={i:set(map(int,r.split()[1:]))for i,r in enumerate(gzip.open(D/'remaining.txt.gz'))if i in IDS}
 assert all(S[i]<=set(eligible[i]) for i in IDS)
 book=list(L[0][0]); index={x:i for i,x in enumerate(book)}
 P=sorted(set.union(*S.values()))[:32]
 words=neighbors.graph()
 F={i:words[i]for i in IDS}
 F[-1]=reduce(and_,F.values())
 charts={i:chart(f)for i,f in F.items()}
 for i in IDS: assert charts[i][0]==list(data())[i]
 for a,c in enumerate(charts[-1][0]):assert any(c==charts[i][0][a]for i in IDS)
 rates=[{q:min(L[i][a][q]for i in IDS)for q in book}for a in range(4)]
 def low(j,k):
    return [r[q]for r,q in zip(rates if k==-1 else L[k],m[j][:4])]
 s=source()
 sp.run(['g++','-std=c++20','-O3','-march=native','-I'+str(A),'-I'+str(D),'-x','c++','-','-o',d/'scan'],input=s,check=True)
 res=dict(classes=IDS,sizes=list(map(len,S.values())),union=len(set.union(*S.values())),shared=len(set.intersection(*S.values())),sample=P,limit=LIMIT,rows={},bank={},
          union_slack=Counter(43-sum(low(j,-1))for j in set.union(*S.values())),
          sample_slack=Counter(43-sum(low(j,-1))for j in P),
          dropped_slots=[[a for a in range(448)if (F[i]^F[-1])>>a&1]for i in IDS],
          source_sha256=hashlib.sha256(s).hexdigest())
 timing={}
 for k in [-1,*IDS]:
    ix=[j for j in P if k==-1 or j in S[k]]
    b=[len(book),*it.chain.from_iterable(book),k]
    for h in (k,*IDS):
        c,l=charts[h]; b.extend(it.chain.from_iterable(c));b.extend(l)
    b.append(len(ix))
    for j in ix:
        allow=sum((j in S[h])<<r for r,h in enumerate(IDS)) if k==-1 else 0
        b.extend([allow,j,*(index[x] for x in m[j][:4]),*low(j,k),*m[j][-1]])
    budget=max(1,int(128-cpu()+t))
    def caps():
        resource.setrlimit(resource.RLIMIT_CPU,(budget,budget))
        resource.setrlimit(resource.RLIMIT_AS,(1800<<20,1800<<20))
    x=sp.run([d/'scan','2',str(LIMIT)],capture_output=True,text=True,check=True,input=' '.join(map(str,b)),preexec_fn=caps)
    z=[list(map(int,line.split()))for line in x.stdout.splitlines()]
    assert [r[0]for r in z]==ix and all(len(r)==5 for r in z)
    res['rows'][k]=z
    res['bank'][k]=x.stderr.splitlines()[:-1]
    timing[k]=list(map(float,x.stderr.splitlines()[-1].split()[1:]))
    print(k,'setup/search',timing[k],'status',Counter(r[-1]for r in z),'nodes',sum(r[-2]for r in z),flush=True)
 status={i:{r[0]:r[-1]for r in z}for i,z in res['rows'].items()}
 for j in P:
    real=[status[k][j]for k in IDS if j in S[k]]
    u=status[-1][j]
    assert u!=0 or 1 not in real
    assert u!=1 or any(real)
 out=dict(checked=res,setup_search_cpu=timing,cpu=cpu()-t,wall=time.monotonic()-w,child_max_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 path=HERE/'pilot.json'
 if '--record'in sys.argv:path.write_text(json.dumps(out,indent=1)+'\n')
 else:assert json.loads(path.read_text())['checked']==json.loads(json.dumps(res))
 print(out['cpu'],out['wall'],out['child_max_kib'])

if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:main(Path(d))
