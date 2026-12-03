#include<bits/stdc++.h>
using namespace std;
using G=array<unsigned,6>;
using P=array<int,6>;
using W=uint64_t;
using K=uint64_t;
int lo(int x,int d){return x%(1<<d)+((x>>d)<<(d+1));}
int del(int x,int d){return x%(1<<d)+((x>>(d+1))<<d);}
W tab[6];
G reorder(G a,P p){
 G g={};int addr[64]={};
 for(int i=1;i<64;i++)addr[i]=addr[i&(i-1)]^(1<<p[countr_zero((unsigned)i)]);
 for(int i=0;i<6;i++)for(auto s=a[i];s;s&=s-1)g[p[i]]|=1u<<del(addr[lo(countr_zero(s),i)],p[i]);
 return g;
}
G flip(G a,int x){
 for(int d=0;d<6;d++)if(x!=d){
    int s=1<<(x-(x>d));
    unsigned b=~0u/((1u<<s)+1);
    a[d]=((a[d]&b)<<s)|((a[d]&~b)>>s);
 }
 return a;
}
W ind(G a,G b){
 unsigned neigh[32]={};int mate[32];unsigned unpaired=0,seen;
 for(int d=0;d<6;d++)for(auto k=a[d]&b[d];k;k&=k-1){
    int x=lo(countr_zero(k),d);int y=x+(1<<d);
    if(popcount((unsigned)x)&1)swap(x,y);neigh[x/2]|=1u<<(y/2);
 }
 fill_n(mate,32,-1);
 auto dfs=[&](auto&dfs,int s)->bool{
    while(neigh[s]&~seen){
       int v=countr_zero(neigh[s]&~seen);seen|=1u<<v;
       if(mate[v]<0||dfs(dfs,mate[v])){mate[v]=s;return true;}
    }return false;
 };
 for(int i=0;i<32;i++){seen=0;if(!dfs(dfs,i))unpaired|=1u<<i;}
 if(popcount(unpaired)<4)return 0;
 unsigned black=unpaired,white=~0u;
 while(unpaired){
    int x=countr_zero(unpaired);unpaired&=unpaired-1;
    for(unsigned mask=neigh[x]&white;mask;mask&=mask-1){
       int y=countr_zero(mask);white^=1u<<y;assert(mate[y]>=0);
       unpaired|=1u<<mate[y];black|=1u<<mate[y];
    }
 }
 W z=0;
 for(int x=0;x<64;x++)if(((popcount((unsigned)x)&1)?white:black)>>(x/2)&1)z|=W(1)<<x;
 while(popcount(z)>36){
    int best=1000,x=0;
    for(W q=z;q;q&=q-1){
       int i=countr_zero(q),score=0;
       for(int j=0;j<6;j++)score+=abs(popcount(tab[j]&(z^(1ull<<i)))*2-popcount(z)+1);
       if(score<best){x=i;best=score;}
    }
    z^=1ull<<x;
 }
 auto score=[&](W m){int c=0;for(auto b:tab){int k=popcount(b&m)-18;c+=k*k;}return c;};
 int q=score(z);
 if(q<=15){
    W nb[64]={};
    for(int i=0;i<6;i++)for(auto k=a[i]&b[i];k;k&=k-1){
       int x=lo(countr_zero(k),i),y=x+(1<<i);
       nb[x]|=1ull<<y;nb[y]|=1ull<<x;
    }
    while(q){
       W best=z;
       for(W free=~z;free;free&=free-1){
          int y=countr_zero(free);
          W hit=z&nb[y];if(popcount(hit)>1)continue;
          for(W mask=hit?hit:z;mask;mask&=mask-1){
             W other=(z^(mask&-mask))|(1ull<<y);int c=score(other);
             if(c<q){best=other;q=c;}
          }
       }
       if(best==z)break;
       z=best;
    }
 }
 return z;
}
K pack(P p){
 sort(p.begin(),p.end());K a=0;for(int i:p)a=a*1024+i;return a;
}
K key(P p){
 K a=pack(p);
 for(auto &t:p)t=((t&31)<<5)|(t>>5);
 return min(a,pack(p));
}
struct State{int count=0,all=0,cost=100;G a={},b={};W z=0;};
int main(int argc,char**argv){
 int lim=atoi(argv[1]),bound=atoi(argv[2]);
 for(int i=0;i<6;i++)for(int x=0;x<64;x++)if(x>>i&1)tab[i]|=1ull<<x;
 vector<G> g(122);for(auto &t:g)for(auto&v:t)cin>>v;
 vector<State> stat(105);unordered_map<K,int>map;
 for(int n=0;n<105;n++){
   P p;for(int &u:p)cin>>u;map[key(p)]=n;
 }
 assert(map.size()==105&&cin);
 for(int x=0;x<122;x++)for(int y=x;y<122;y++){
   P p={0,1,2,3,4,5};
   do{
      G a=g[x];P pairs;
      for(int d=0;d<6;d++)pairs[d]=32*popcount(a[p[d]])+popcount(g[y][d]);
      auto it=map.find(key(pairs));if(it==map.end())continue;
      auto &r=stat[it->second];r.all+=64;
      if(r.cost<=bound||r.count>=lim)continue;
      G b=reorder(g[y],p);
      for(int t=0;t<64;t++){
        if(t)b=flip(b,countr_zero((unsigned)t));
        r.count++;
        W z=ind(a,b);if(!z)continue;
        int c=0;for(auto m:tab)c=max(c,abs(popcount(m&z)-18));
        if(c<r.cost)r.a=a,r.b=b,r.z=z,r.cost=c;
        if(r.cost<=bound)break;
      }
   }while(next_permutation(p.begin(),p.end()));
 }
 for(auto r:stat){
    cout<<r.all<<" "<<r.count<<" "<<r.z<<" "<<r.cost;
    for(auto a:{r.a,r.b})for(auto u:a)cout<<" "<<u;cout<<endl;
 }
}
