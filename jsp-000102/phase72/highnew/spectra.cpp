#define HELPER_ONLY
#include "match.cpp"
#undef main

#include "joint.h"
using V=array<int,6>;
struct Job{vector<G>v;};
V quota(G g){V x;for(int i=0;i<6;i++)x[i]=popcount(g[i]);return x;}
int main(){
 for(int i=0;i<6;i++){
   int k=0;for(int x=0;x<64;x++)if(!(x>>i&1))a[i][k++]=(popcount((unsigned)x)%2)?x^(1<<i):x;
 }
 int n;cin>>n;
 map<V,Job> bank;set<V>valid;
 for(int j=0;j<n;j++){
    G f;for(auto&x:f)cin>>x;V s=quota(f);bank[s].v.push_back(pack(f));sort(s.begin(),s.end());valid.insert(s);
 }
 int id;while(cin>>id){
 W holes,H=0;cin>>holes;for(int x=0;x<64;x++)if(!(holes>>x&1))H|=1ull<<((x>>1)+32*(popcount((U)x)%2));G q[2];for(auto&g:q)for(auto&b:g)cin>>b;
 V req;for(int i=0;i<6;i++)req[i]=85-popcount(q[0][i])-popcount(q[1][i]);
 auto invert=[&](V v){for(int i=0;i<6;i++)v[i]=req[i]-v[i];return v;};
 map<V,int> results[2];long pairs=0;
 map<V,set<G>>solutions[2];
 for(int pass=0;pass<2;pass++)for(int j=0;j<2;j++){
 int p[6]={0,1,2,3,4,5};do{
    vector<tuple<Job*,int*,set<G>*,int>>jobs;
    for(auto &[s,job]:bank){
       V v;for(int i=0;i<6;i++)v[i]=s[p[i]];
       V other=invert(v);sort(other.begin(),other.end());
       if(!valid.count(other))continue;
       auto [z,_]=results[j].try_emplace(v,25);
       int lim=pass?43-results[1-j].at(invert(v)):0;
       if(pass&&z->second>lim)continue;
       jobs.emplace_back(&job,&z->second,pass?&solutions[j][v]:nullptr,lim);
    }
    if(jobs.empty())continue;
    for(int t=0;t<64;t++){
        int im[64];im[0]=t;for(int x=1;x<64;x++)im[x]=im[x&(x-1)]^(1<<p[countr_zero((U)x)]);
        G near={};
        for(int i=0;i<6;++i)for(U m=q[j][i];m;m&=m-1){
           int x=im[a[i][countr_zero(m)]];if(popcount((U)t)%2)x^=1<<p[i];
           near[p[i]]|=1u<<(x>>1);
        }
        for(auto [b,r,keep,limit]:jobs){
          if(!pass){
           for(auto f:b->v){++pairs;int m=matching(f,near,*r-1);if(m<*r)*r=m;}
          }else for(auto f:b->v){
           if(matching(f,near,limit)>limit)continue;
           G w={};for(int d=0;d<6;d++)for(int x:a[d]){
             int y=im[x];if(popcount((U)t)%2)y^=1<<p[d];
             if(f[p[d]]>>(y>>1)&1)w[d]|=1u<<(x>>1);
           }
           keep->insert(w);
          }
        }
    }
 }while(next_permutation(p,p+6));}
 int best=64,bad=0,mn=32;
 for(auto [v,i]:results[0]){int j=results[1].at(invert(v));best=min(best,i+j);mn=min({mn,i,j});bad+=(i+j<=43);}
 long cross=0,room=0,unknown=0;
 G u=pack(q[0]),v=pack(q[1]);
 for(auto& [s,gs]:solutions[0])for(auto f:gs)for(auto g:solutions[1].at(invert(s))){
    cross++;if(matching(f,g,28)>28)continue;room++; if(room>160000){unknown++;continue;}
    int k=check(u,v,f,g,H);
    if(k==1){cerr<<id<<endl;return 1;}
    unknown+=k!=0;
 }
 cout<<cross<<" "<<room<<" "<<unknown<<" "<<id<<" "<<pairs<<" "<<mn<<" "<<best<<" "<<results[0].size()<<" "<<bad<<endl;
 }
}



