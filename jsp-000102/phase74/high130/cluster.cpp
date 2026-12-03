#include<bits/stdc++.h>
using namespace std;
using U=unsigned;using W=uint64_t;using G=array<U,6>;using V=array<int,5>;
struct Iso{
 int p[6],dest[6][32];
 G transform(const G&w)const{
  G v{};for(int i=0;i<6;i++)for(U z=w[i];z;z&=z-1)v[p[i]]|=1u<<dest[i][countr_zero(z)];
  return v;
 }
};
Iso mapping(int *p,int t){
 Iso a;for(int i=0;i<6;i++)a.p[i]=p[i];
 for(int i=0;i<6;i++)for(int x=0;x<64;x++)if(!(x>>i&1)){
   int y=t;for(int j=0;j<6;j++)if(x>>j&1)y^=1<<p[j];
   int l=(1<<p[i])-1,m=(1<<i)-1;
   a.dest[i][(x&m)|((x>>1)&~m)]=(y&l)|((y>>1)&~l);
 }
 return a;
}
V quota(G g){V q;for(int i=0;i<5;i++)q[i]=popcount(g[i]);return q;}
using Key=pair<unsigned,V>;
vector<Iso>A;
struct Align{
 Key best{~0u,{}};vector<int> opts;
 Align(Key k){
  for(int j=0;j<int(A.size());j+=2){
    const auto &a=A[j];Key c={};
    for(U z=k.first;z;z&=z-1)c.first|=1u<<a.dest[5][countr_zero(z)];
    if(c.first>best.first)continue;
    for(int d=0;d<5;d++)c.second[a.p[d]]=k.second[d];
    if(c>best)continue;if(c<best){opts.clear();best=c;}
    opts.push_back(j);opts.push_back(j+1);
  }
 }
 G apply(const G&g){G v;v.fill(~0u);for(int j:opts)v=min(v,A[j].transform(g));return v;}
};
int size(G w){int n=0;for(U u:w)n+=popcount(u);return n;}
G both(G a,G b){for(int i=0;i<6;i++)a[i]&=b[i];return a;}
struct Bucket{G core;vector<G> list;};
using It=vector<G>::iterator;
void split(It i,It j,int threshold,vector<Bucket>&out){
 G core=*i;
 for(auto p=i+1;p<j;p++)core=both(core,*p);
 if(size(core)>=threshold){out.push_back({core,vector<G>(i,j)});return;}
 if(j-i<=320){
   int start=out.size();
   while(i!=j){
     int best=-1,score=threshold-1;
     for(int t=start;t<int(out.size());t++){
       int k=size(both(out[t].core,*i));if(k>score)score=k,best=t;
     }
     if(best<0)out.push_back({*i,{*i}});
     else{out[best].core=both(out[best].core,*i);out[best].list.push_back(*i);}
     ++i;
   }
   return;
 }
 int c[160]={};for(auto p=i;p<j;p++)for(int d=0;d<5;d++)
   for(U z=(*p)[d]^core[d];z;z&=z-1)c[32*d+countr_zero(z)]++;
 int best=0;for(int d=1;d<160;d++)if(abs(2*c[d]-(j-i))<abs(2*c[best]-(j-i)))best=d;
 auto mid=stable_partition(i,j,[&](auto r){return (r[best/32]>>(best%32)&1);});
 assert(i<mid&&mid<j);split(i,mid,threshold,out);split(mid,j,threshold,out);
}
int main(int ac,char**av){
 int p[6]={0,1,2,3,4,5};do{for(int t=0;t<32;t++)for(int s:{0,32})A.push_back(mapping(p,t+s));}while(next_permutation(p,p+5));
 for(int n:{25,26}){
   map<Key,Align> cache;map<Key,vector<G>> jobs;
   int k;cin>>k;set<G> seen;
   for(int t=0;t<k;t++){
     G w;for(auto&u:w)cin>>u;int orbit;cin>>orbit;
     int d=0;while(popcount(w[d])!=n)d++;
     swap(p[5],p[d]);G v=mapping(p,0).transform(w);swap(p[5],p[d]);
     Key key{~v[5],quota(v)};auto &a=cache.try_emplace(key,key).first->second;
     auto u=a.apply(v);assert(seen.insert(u).second);jobs[a.best].push_back(u);
   }
   cout<<n<<" "<<k<<" "<<cache.size()<<" "<<jobs.size()<<endl;
   for(auto&[key,v]:jobs)sort(v.begin(),v.end());
   for(int a=2;a<ac;a++){
     int gap=atoi(av[a]);ofstream out(string(av[1])+"/"+to_string(n)+"-"+av[a]);int total=0;
     set<G>check;
     for(auto&[key,v]:jobs){
        vector<Bucket>b;split(v.begin(),v.end(),130-gap,b);total+=b.size();
        for(auto &r:b){
          out<<r.list.size();
          for(U u:r.core)out<<" "<<u;
          for(auto w:r.list){
             assert(check.insert(w).second&&w[5]==r.core[5]&&quota(w)==key.second&&both(w,r.core)==r.core);
             for(U u:w)out<<" "<<u;
          }
          out<<"\n";
        }
     }
     assert(check==seen);cout<<gap<<" "<<total<<endl;
   }
 }
}
