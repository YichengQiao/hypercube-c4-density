"""Exhaust all physical prism pairs in eight deterministic random charts per supported quota.

The threshold is matching number at most 27, since 37 independent
sites must be available in a bipartite intersection on 64 vertices.
Only the 247-edge near side is investigated.
"""
from pilot import *
import tempfile,subprocess,random,sys
SOURCE=r"""
#include<bits/stdc++.h>
using namespace std;
using U=unsigned;using G=array<U,6>;using Q=array<int,5>;using A=array<U,32>;
U slot(int x,int i){return (x&((1<<i)-1))|((x>>(i+1))<<i);}
int vertex(int x,int i){return (x&((1<<i)-1))|((x>>i)<<(i+1));}
struct Move{
 array<int,6> p;
 array<int,64> point;
 Move(array<int,6> axes,int t):p(axes){
   point[0]=t;
   for(U z=1;z<64;z++)point[z]=point[z&(z-1)]^(1<<p[countr_zero(z)]);
 }
 G apply(G v)const{
   G a{};
   for(int d=0;d<6;d++)for(U t=v[d];t;t&=t-1)
     a[p[d]]|=1u<<slot(point[vertex(countr_zero(t),d)],p[d]);
   return a;
 }
};
using Bank=map<U,map<Q,set<A>>>;
Bank build(set<U> want,const vector<Move>&actions,int mark){
 int n;cin>>n;Bank bank;
 while(n--){
    G s;for(auto&v:s)cin>>v;
    array<int,6>p{0,1,2,3,4,5};int i=0;while(popcount(s[i])!=mark)i++;
    swap(p[i],p[5]);s=Move(p,0).apply(s);
    for(auto &t:actions){
       U h=0;
       for(U u=~s[5];u;u&=u-1)h|=1u<<(t.point[countr_zero(u)]&31);
       if(!want.contains(h))continue;
       G v=t.apply(s);assert(h==~v[5]);
       Q q;for(int i=0;i<5;i++)q[i]=popcount(v[i]);
       A adj{};
       for(U j=0;j<32;j++){
          int x=j|((popcount(j)&1)<<5);
          for(int d=0;d<6;d++)if(v[d]>>slot(x,d)&1)adj[j]|=1u<<((x^(1<<d))&31);
       }
       bank[h][q].insert(adj);
    }
 }
 return bank;
}
int rank27(A a,const A &b){
 U open=~0u,rem=0;int mate[32],n=0;
 for(int i=0;i<32;i++){
    a[i]&=b[i];U t=a[i]&open;
    if(t){if(++n>27)return 28;int j=countr_zero(t);mate[j]=i;open^=1u<<j;}
    else rem|=1u<<i;
 }
 auto aug=[&](auto&self,U&seen,int i)->bool{
     U avail=a[i]&open;
     if(avail){int j=countr_zero(avail);open^=1u<<j;mate[j]=i;return true;}
     while(U u=a[i]&~seen){
        int j=countr_zero(u);seen|=1u<<j;
        if(self(self,seen,mate[j])){mate[j]=i;return true;}
     }
     return false;
 };
 for(;rem;rem&=rem-1){U seen=0;if(aug(aug,seen,countr_zero(rem))&&++n>27)return 28;}
 assert(n>=26);return n;
}
struct Job{int id;U h,l;Q q;};
int main(){
 int n;cin>>n;vector<Job>jobs(n);set<U>a,b;
 for(auto&v:jobs){
    cin>>v.id>>v.h>>v.l;for(auto&i:v.q)cin>>i;
    a.insert(v.h);b.insert(v.l);
 }
 array<int,6>p{0,1,2,3,4,5};vector<Move>actions;
 do{for(int t=0;t<64;t++)actions.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()-1));
 Bank lo=build(a,actions,26),hi=build(b,actions,25);
 auto t=clock();
 for(auto v:jobs){
   long z[3]={};
   for(auto&[r,gs]:lo[v.h]){
     Q d;for(int j=0;j<5;j++)d[j]=v.q[j]-r[j];
     auto&f=hi[v.l][d];vector<A>arr(f.begin(),f.end());
     for(auto&x:gs)for(auto&y:arr)z[rank27(x,y)-26]++;
   }
   cout<<v.id<<" "<<z[0]<<" "<<z[1]<<" "<<z[2]<<endl;
 }
 cerr<<double(clock()-t)/CLOCKS_PER_SEC;
}
"""
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def main(rec):
    t=cpu();wall=time.monotonic();rng=random.Random(7349)
    rows=read(J/'phase73/near247/37.json.gz')['checked']['rows']
    groups=collections.defaultdict(list);info={}
    for i,n in read(D/'jobs.json.gz'):
        groups[tuple(rows[i][3:])].append(i);info[i]=n
    jobs=[]
    for q,choices in sorted(groups.items()):
        for i in rng.sample(choices,8):
            h=rows[i][0]
            a,b=sorted([sum(1<<j for j in range(32)if h>>(2*j+c)&1)for c in (0,1)],key=int.bit_count)
            jobs.append([i,a,b,*q])
    lo=read(J/'phase73/min37/prisms.json.gz')['low']
    hi=[r[:6]for r in read(J/'phase64/census/atlas131.json.gz')['graphs']if 25 in spec(r)]
    lines=[]
    for s in (jobs,lo,hi):
        lines+=[str(len(s))]+[' '.join(map(str,r))for r in s]
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'sample'
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',exe],input=SOURCE.encode(),check=True)
        r=subprocess.run([exe],input='\n'.join(lines),capture_output=True,text=True,timeout=12,check=True)
    report=[list(map(int,s.split()))for s in r.stdout.splitlines()]
    for (i,a,b,c),j in zip(report,jobs,strict=True):assert i==j[0]and a+b+c==info[i]
    totals=list(map(sum,zip(*report)))[1:]
    ck=dict(seed=7349,per_quota=8,quota_count=len(groups),rows=report,totals=totals)
    s=dict(checked=ck,cpu_s=cpu()-t,wall_s=time.monotonic()-wall,match_cpu_s=float(r.stderr),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if rec:(D/'sample.json').write_text(json.dumps(s,indent=1)+'\n')
    assert read(D/'sample.json')['checked']==ck
    print(totals,{k:v for k,v in s.items()if k!='checked'})
if __name__=='__main__':main('--record'in sys.argv)
