#define SCAN
#include "calc.cpp"
using U=unsigned;using A=Adj;
#include "match.h"
#include <unistd.h>
G common(G x,G y){for(int k=0;k<6;k++)x[k]&=y[k];return x;}
int mass(G x){int n=0;for(U z:x)n+=popcount(z);return n;}
struct Node{
 G core,possible,need;A ad;
 W must;
 int n,l,r,weight;
 R q;
};
W shrink(W z){
 W r=0;for(;z;z&=z-1){int i=countr_zero(z);r|=1ull<<((i&31)+32*(1^(popcount(U(i))&1)));}return r;
}
W unshrink(W z){
 W r=0;for(;z;z&=z-1){int i=countr_zero(z);r|=1ull<<val(i&31,1^(i>>5));}return r;
}
vector<Node> tree;
using It=vector<G>::iterator;
int build(It begin,It end,bool hi){
 Node o{};o.core=*begin;o.q=spectrum(*begin);o.n=end-begin;
 for(auto p=begin;p!=end;p++){o.core=common(o.core,*p);assert(spectrum(*p)==o.q&&o.core[5]==(*p)[5]);for(int i=0;i<6;i++)o.possible[i]|=(*p)[i];}
 if(o.n==1){
    auto f=required(o.core);if(!hi)assert(!f.n);o.must=shrink(f.must);o.need=f.need;
 }else{
    int c[160]={};for(auto p=begin;p<end;p++)for(int i=0;i<5;i++)for(U v=(*p)[i]^o.core[i];v;v&=v-1)c[32*i+countr_zero(v)]++;
    int k=0;for(int i=1;i<160;i++)if(abs(2*c[i]-o.n)<abs(2*c[k]-o.n))k=i;
    auto m=stable_partition(begin,end,[&](G g){return (g[k/32]>>(k%32))&1;});assert(begin<m&&m<end);
    o.l=build(begin,m,hi);o.r=build(m,end,hi);
    o.must=tree[o.l].must&tree[o.r].must;o.need=common(tree[o.l].need,tree[o.r].need);
 }
 o.ad=adj(o.core);o.weight=mass(o.core);tree.push_back(o);return int(tree.size())-1;
}
vector<int> read(const char*name,bool hi){
 vector<int>ids;ifstream f(name);assert(f);int n;
 while(f>>n){G a;for(U&v:a)f>>v;vector<G>g(n);for(auto&x:g)for(U&v:x)f>>v;assert(f);
 int k=build(g.begin(),g.end(),hi);assert(tree[k].core==a);ids.push_back(k);}
 return ids;
}
struct Task{G m;int lo,hi,id,cap;};
struct Data{vector<G>b;};
#ifdef GPU
#include "gpu.h"
#endif
pair<int,W> characterize(A a,W need){
   W forbidden=0;
   if(need)for(int i=0;i<32;i++){
      if(need>>i&1)forbidden|=W(a[i])<<32;
      if((need>>32)&a[i])forbidden|=1ull<<i;
   }
   if(forbidden&need)return {99,0};
   int base=popcount(forbidden);W drop=forbidden|need;
   if(need)for(int i=0;i<32;i++){if(drop>>i&1)a[i]=0;else a[i]&=~U(drop>>32);}
   Match sol(a,27-base);
   int z=base+sol.n;
   if(z==27)need|=sol.core(a)&~drop;
   return {z,need};
}
#include "cores.h"
struct L{int id,mv;G core;};
struct Raw{G l,h;W z;U q;U padding=0;};static_assert(sizeof(Raw)==64);
int main(int ac,char**av){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int row=atoi(av[3]),stride=atoi(av[4]),thresh=atoi(av[5]);assert(stride>0);
 array<int,6>p={0,1,2,3,4,5};do{for(int i=0;i<64;i++)T.emplace_back(p,i);}while(next_permutation(p.begin(),p.end()-1));
 auto his=read(av[1],true),los=read(av[2],false);
 map<R,int>wanted;for(int i=0;i<9;i++){R r;for(int&t:r)cin>>t;assert(cin);if(row<0||row==i)wanted[r]=i;}
 map<R,vector<L>>by;
 for(int id:los)for(int i=0;i<int(T.size());i++){
   R q;for(int d=0;d<5;d++)q[T[i].p[d]]=tree[id].q[d];
   by[q].push_back({id,i,T[i].push(tree[id].core)});
 }
 vector<L>labels;Data dat;map<R,pair<int,int>>ix;
 for(auto&[q,v]:by){int start=labels.size();for(auto z:v){labels.push_back(z);dat.b.push_back(Stage(z.core,adj(z.core)).q);}ix[q]={start,labels.size()};}
 assert(dat.b.size()<=1600000);dat.b.resize(1600000);
#ifdef GPU
 Filter filt(dat,av[6]);
#endif
 array<array<long,12>,9>ct{};
 vector<Task>query;vector<pair<int,U>>meta;
 auto run=[&](){
   if(query.empty())return;
   vector<array<int,2>>candidates;
#ifdef GPU
   filt.pass(query,[&](int i,int j){candidates.push_back({i,j});});
   sort(candidates.begin(),candidates.end());
#else
   for(int i=0;i<int(query.size());i++){
      auto t=query[i];for(int j=t.lo;j<t.hi;j++){
          G g=common(t.m,dat.b[j]);
          if(!excess<5,0,1,2,3,4>(g)&&!excess<3,2,1,5,4,0>(g)&&!excess<1,4,0,3,2,5>(g)&&!excess<4,3,1,0,5,2>(g))candidates.push_back({i,j});
      }
   }
#endif
   for(auto [i,j]:candidates){
      auto [id,quota]=meta[i];auto &s=ct[id];s[1]++;
      L a=labels[j];auto &f=T[a.mv];
      auto solve=[&](auto&&self,int hi,int lo,G low,const A&adjlow,bool origin)->void{
        const auto &u=tree[hi],&v=tree[lo];s[2]++;
        if(u.must&&common(u.need,low)!=u.need){
           if(v.n==1||common(u.need,f.push(v.possible))!=u.need)return;
        }
        A commonadj;for(int d=0;d<32;d++)commonadj[d]=adjlow[d]&u.ad[d];
        auto[n,core]=characterize(commonadj,u.must);if(n>27)return;
        if(origin)s[3]++;
        int score=u.weight+v.weight-51+popcount(core);
                if(score>=thresh||(u.n==1&&v.n==1)){
            auto emit=[&](G x,G y,W f){
              s[4]++;s[5]+=u.n*v.n;s[6+(n>=27)]++;s[8]+=mass(x)+mass(y)-51+popcount(f);
              Raw r{x,y,unshrink(f),quota};cout.write((char*)&r,64);
            };
            if(u.n==1&&v.n==1){
               if(n<27){
                  for(W o:forest(commonadj)){
                    auto [m,c]=characterize(commonadj,o|u.must);if(m<=27)emit(low,u.core,c);
                  }
               }else emit(low,u.core,core);return;
            }
            G mask=induce(unshrink(core));
            G mx=common(mask,low),my=common(mask,u.core),loP{};
            G loM,hiM;loM.fill(~0u);hiM=loM;
            int cnt=0;
            for(int i=lo-2*v.n+2;i<=lo;i++)if(tree[i].n==1){
               G x;
               if(v.n>1){
                   // Transform only the sparse extra slots beyond the low core.
                   G b=tree[i].core;for(int j=0;j<6;j++)b[j]^=v.core[j];
                   x=f.push(b);for(int j=0;j<6;j++)x[j]|=low[j];
               }else x=low;
               if(common(u.need,x)!=u.need||nonzero(common(my,x)))continue;
               ++cnt;loM=common(loM,x);for(int j=0;j<6;j++)loP[j]|=x[j];
            }
            if(!cnt)return;
            W can=0,need=~0ull;cnt=0;mx=common(mask,loM);
            for(int i=hi-2*u.n+2;i<=hi;i++)if(tree[i].n==1){
                auto&t=tree[i];
                if(common(t.need,loP)!=t.need||nonzero(common(mx,t.core)))continue;
                if((t.must&~core)&&nonzero(common(induce(unshrink(core|t.must)),common(t.core,loM))))continue;
                ++cnt;need&=t.must;hiM=common(hiM,t.core);
            }
            if(!cnt)return;
            if(loM!=low||hiM!=u.core||(need&~core)){
               A tightened=adj(common(loM,hiM));
               auto [m,c]=characterize(tightened,core|need);
               if(m>27)return;core=c;
            }
            emit(loM,hiM,core);return;
            
        }
        if(v.n==1||(u.n>1&&u.weight<=v.weight)){
          self(self,u.l,lo,low,adjlow,false);self(self,u.r,lo,low,adjlow,false);
        }else for(int k:{v.l,v.r}){auto w=f.push(tree[k].core);self(self,hi,k,w,adj(w),false);}
      };
      solve(solve,query[i].id,a.id,a.core,adj(a.core),true);
   }
   query.clear();meta.clear();
 };
 int qsize=0;
 for(int i=0;i<int(his.size());i+=stride){
    int id=his[i];const auto &g=tree[id];auto a=Stage(g.core,g.ad).q;
    for(auto [q,zz]:ix){auto[lo,hi]=zz;R qsum=q;U key=0;
      for(int d=0;d<5;d++){qsum[d]+=g.q[d];key|=U(qsum[d])<<(6*d);}
      sort(qsum.begin(),qsum.end());if(!wanted.count(qsum))continue;
      int r=wanted.at(qsum);ct[r][0]+=hi-lo;query.push_back({a,lo,hi,id,27});meta.emplace_back(r,key);
      qsize+=hi-lo;if(qsize>=8000000){run();qsize=0;}
    }
 }
 run();assert(cout);for(auto&v:ct){for(long s:v)cerr<<s<<" ";cerr<<"\n";}
}


