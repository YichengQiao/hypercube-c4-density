// Two existing enumerators provide the chart arithmetic. Their mains are never called.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_main
#include "../deg/extend.cpp"
#undef main
#include <bit>
namespace extra {
#define main unused_second
#include "compat.cpp"
#undef main
}
#pragma GCC diagnostic pop
using I=__uint128_t;
using Plan=array<pair<G,uint32_t>,2>;
struct Plac {extra::Near r;array<uint32_t,2> links;};
using Cube=array<uint64_t,6>;
uint32_t unpack[5][65536];
Cube cube(G x,G y,uint32_t w){
 Cube c;
 for(int i=0;i<5;i++)c[i]=uint64_t(unpack[i][x[i]]) | uint64_t(unpack[i][y[i]])<<32;
 c[5]=w;return c;
}
int price(Cube a,Cube b){
 uint64_t used,m;
 for(int j=0;j<6;j++)a[j]&=b[j];
 #define DIR(j) m=a[j]&~(used|(used>>(1<<j))); used|=m|(m<<(1<<j))
 used=0;DIR(5);DIR(0);DIR(1);DIR(2);DIR(3);DIR(4);int u=popcount(used);
 used=0;DIR(4);DIR(3);DIR(2);DIR(1);DIR(0);DIR(5);u=max(u,popcount(used));
 used=0;DIR(0);DIR(1);DIR(2);DIR(3);DIR(4);DIR(5);u=max(u,popcount(used));
 return u/2;
}
int matching3(Plan AB,Plan CD,G a,G c,G q,G r,uint32_t w,int z){
 // three blocks X0,X1,Dz; missing D(1-z)
 I adj[96]={};
 auto push=[&](int x,int y){
     if((N(x%32)+(x/32==1)+(x/32==2)*(1+z))%2)swap(x,y);
     adj[x]|=I(1)<<y;
 };
 int k=0;
 for(auto [x,y]:{pair(a,c),pair(q,r),pair(AB[z].first,CD[z].first)}){
     for(int j=0;j<5;++j)for(unsigned u=x[j]&y[j];u;u&=u-1){
         int p=add(__builtin_ctz(u),j)+32*k;
         push(p,p+(1<<j));
     }
     ++k;
 }
 for(unsigned u=w;u;u&=u-1){int p=__builtin_ctz(u);push(p,p+32);}
 for(unsigned u=AB[z].second&CD[z].second;u;u&=u-1){int p=__builtin_ctz(u);push(p+32*z,p+64);}
 int back[96];fill_n(back,96,-1);
 I todo;
 auto dfs=[&](auto self,int x)->bool{
     while(I w=adj[x]&todo){
         int j=(uint64_t)w?countr_zero((uint64_t)w):64+countr_zero((uint64_t)(w>>64));
         todo^=I(1)<<j;
         if(back[j]<0||self(self,back[j])){back[j]=x;return true;}
     }
     return false;
 };
 int size=0;I flag=0;
 for(int i=0;i<96;++i){todo=~I(0);size+=dfs(dfs,i);}
 for(int i=0;i<96;++i)if(back[i]>=0){assert(adj[back[i]]>>i&1);flag|=I(1)<<back[i];}
 assert(popcount((uint64_t)flag)+popcount((uint64_t)(flag>>64))==size);
 return size;
}
int main(int argc,char**argv){
 int C=argc>2?atoi(argv[2]):107,T=217-C;
 int first=argc>3?atoi(argv[3]):0,last=argc>4?atoi(argv[4]):9999,serial=-1;
 vector<Plac> g(448);
 for(auto&[r,joins]:g){
     cin>>r.id>>r.axis>>r.side;r.A.bit=r.B.bit=5;
     for(auto&v:r.A.dirs)cin>>v;
     for(auto&v:r.B.dirs)cin>>v;
     for(auto&v:joins)cin>>v;
 }
 set<S> elastic;
 for(int i=0;i<557;++i){
     S q;for(int&j:q)cin>>j;sort(q.begin(),q.end());elastic.insert(q);
 }
 init();
 for(int j=0;j<5;j++)for(int k=1;k<65536;k++)unpack[j][k]=unpack[j][k&(k-1)] | (1u<<add(__builtin_ctz(k),j));
 for(auto &[t,id,j,x0,x1,w]:roots)if(t==25+C){
     ++serial;
     if(serial<first||serial>=last)continue;
     int pilot=argc>1?atoi(argv[1]):448;
     map<S,map<G,vector<Plan>>> opts;
     map<S,vector<pair<int,Plan>>> loose;
     for(auto &a:extend(x0))if(get<0>(a)==131&&n(get<1>(a))>=T-56)
         for(auto &b:extend(x1))if(get<0>(b)==131&&n(get<1>(a))+n(get<1>(b))==T){
             S q=spec(get<1>(a))+spec(get<1>(b));
             opts[q][get<1>(a)].push_back({pair(get<1>(a),get<2>(a)),pair(get<1>(b),get<2>(b))});
         }
     S dense=spec(x0)+spec(x1);auto cubeX=cube(x0,x1,w);
     int k=0;
     array<long,8> totals{};
     for(auto &[r,L]:g){
         if(k++>=pilot&&pilot>=0)break;
         G A[]={extra::cut(r.A,0),extra::cut(r.A,1)},B[]={extra::cut(r.B,0),extra::cut(r.B,1)};
         S sub=spec(A[0])+spec(A[1])+spec(B[0])+spec(B[1]);
         for(int u=0;u<int(maps.size());u+=pilot<0?32:1){
             auto &p=maps[u];
             S q;for(int i=0;i<5;++i)q[p.p[i]]=85-sub[i]-dense[p.p[i]];
             if(!loose.count(q)){
                 auto&ls=loose[q];
                 for(int z=0;z<2;++z)for(auto [e,d,u]:extend(z?x1:x0))if(e==132&&n(d)>=T-56){
                     S v=spec(d);for(int i=0;i<5;++i)v[i]=q[i]-v[i];sort(v.begin(),v.end());
                     if(T-n(d)>=55&&!elastic.count(v))continue;
                     if(T-n(d)==54&&(v[0]<6||v[4]>16||v[0]+v[1]<18||v[3]+v[4]>24))continue;
                     Plan plan{};plan[z]={d,u};ls.emplace_back(z,plan);
                 }
             }
             if(opts[q].empty()&&loose[q].empty()){if(pilot>=0)u+=31;continue;}
             if(pilot<0){totals[0]+=64;continue;}
             for(int flip=0;flip<2;++flip){
                 totals[0]++;
                 G l=p(A[flip]),rgt=p(A[!flip]); uint32_t common=w&p(r.A.dirs[5]);
                 if(price(cube(l,rgt,common),cubeX)+T+104-200>43)continue;
                 int v=extra::inner(l,rgt,x0,x1,common);if(v+T+104-200>43)continue;
                 totals[1]++;
                 Plan bp={pair(p(B[flip]),p(L[flip])),pair(p(B[!flip]),p(L[!flip]))};
                 map<pair<int,G>,int> cache;
                 auto cost=[&](int j,G d){
                     auto pos=pair(j,d);
                     auto [it,make]=cache.try_emplace(pos,0);
                     if(make)it->second=extra::matching(bp[j].first,d);
                     return it->second;
                 };
                 for(auto &[z,f]:loose[q]){
                     int missing=n(bp[1-z].first)+T-100-n(f[z].first);
                     if(v+missing+cost(z,f[z].first)>43)continue;
                     totals[2]++;
                     int allow=43-matching3(bp,f,l,x0,rgt,x1,common,z);
                     if(allow>=missing){
                         totals[3]++;
                         cout<<"open "<<id<<" "<<k-1<<" "<<(&p-&maps.front())<<" "<<flip<<" "<<z<<" "<<allow<<" "<<missing<<" ";
                         for(auto u:f[z].first)cout<<u<<" ";cout<<f[z].second<<endl;
                     }
                 }
                 for(auto &[head,subsets]:opts[q]){
                     int c0=cost(0,head);
                     if(v+c0+n(bp[1].first)+T-100-n(head)>43)continue;
                     for(auto &f:subsets){
                     totals[4]++;
                     int c1=cost(1,f[1].first);
                     if(v+c0+c1>43)continue;
                     totals[5]++;
                     if(matching3(bp,f,l,x0,rgt,x1,common,0)+c1<=43&&
                     matching3(bp,f,l,x0,rgt,x1,common,1)+c0<=43)totals[6]++;
                     }
                 }
             }
         }
     }
     cout<<id;for(auto v:totals)cout<<" "<<v;cout<<endl;
 }
}

