// Independent physical development. No dependency on base.h or phase70's filter.
#include<bits/stdc++.h>
using namespace std;
using U=uint32_t;using G=array<U,5>;using Key=array<U,24>;
struct R{G a,b;U sel;};
int ep[5][16],slot[5][32];
int count(G g){int n=0;for(U x:g)n+=popcount(x);return n;}
struct Iso{
 int d[5];uint8_t v[32];uint16_t dest[5][16];
 G map(G g)const{G n={};for(int i=0;i<5;i++){U s=0;for(U t=g[i];t;t&=t-1)s|=dest[i][countr_zero(t)];n[d[i]]=s;}return n;}
 U move(U w)const{U a=0;for(;w;w&=w-1)a|=1u<<v[countr_zero(w)];return a;}
};
struct Join{
 U adj[32]={};
 Join(G g,G h){for(int i=0;i<5;i++)for(U s=g[i]&h[i];s;s&=s-1){
   int x=ep[i][countr_zero(s)],y=x^(1<<i);adj[x]|=1u<<y;adj[y]|=1u<<x;}}
 // Include one vertex and exclude its neighbors, or exclude that vertex.
 // In the linked branch the second room's available set shrinks whenever
 // a first-room vertex is included at a doubly joined site.
 bool feasible(U free,int need,const Join*other=nullptr,U closed=0,U avail=~0u)const{
    if(need==0)return !other||other->feasible(avail,13);
    int room=popcount(free)-need;if(room<0)return false;
    if(other&&popcount(avail)<13)return false;
    U rem=free;int node=-1,best=-1;
    while(rem){
       int x=countr_zero(rem);rem&=rem-1;U w=rem&adj[x];
       if(w){rem&=~(w&-w);if(--room<0)return false;}
    }
    for(U t=free;t;t&=t-1){
       int x=countr_zero(t),n=popcount(adj[x]&free);
       if(n>best){node=x;best=n;}
    }
    if(!best&&!other)return true;
    U bit=1u<<node;
    if(feasible(free&~(bit|adj[node]),need-1,other,closed,avail&~(bit&closed)))return true;
    return feasible(free^bit,need,other,closed,avail);
 }
};
int main(){
 for(int i=0;i<5;i++){int k=0;for(int x=0;x<32;x++)if(!(x>>i&1)){
      ep[i][k]=x;slot[i][x]=slot[i][x+(1<<i)]=k++;}}
 vector<Iso> group;array<int,5> ax={0,1,2,3,4};
 do{for(int t=0;t<32;t++){
   Iso p;copy(ax.begin(),ax.end(),p.d);
   for(int x=0;x<32;x++){int a=t;for(int i=0;i<5;i++)if(x>>i&1)a^=1<<ax[i];p.v[x]=a;}
   for(int i=0;i<5;i++)for(int k=0;k<16;k++)p.dest[i][k]=1u<<slot[ax[i]][p.v[ep[i][k]]];
   group.push_back(p);
 }}while(next_permutation(ax.begin(),ax.end()));
 int n;cin>>n;set<Key> target,seen;for(int t=0;t<n;t++){
     Key row;for(auto&u:row)cin>>u;target.insert(row);
 }
 vector<R> P,Q;int total;
 while(cin>>total){
   U w[6];for(auto&u:w)cin>>u;
   for(int h=0;h<6;h++){
     if(total<132&&popcount(w[h])!=23)continue;
     R r={};
     int addr[64];for(int x=0,y=0;x<64;x++)if(!(x>>h&1)){addr[x]=addr[x+(1<<h)]=y++;}
     for(int i=0;i<6;i++){
       int k=0;for(int x=0;x<64;x++)if(!(x>>i&1)){
          if(w[i]>>k&1){
             if(h==i)r.sel|=1u<<addr[x];
             else{int d=i-(i>h);auto&g=(x>>h&1)?r.b:r.a;
                g[d]|=1u<<slot[d][addr[x]];}
          }k++;
       }
     }
     if(popcount(r.sel)==23)Q.push_back(r);
     if(total==132){P.push_back(r);swap(r.a,r.b);P.push_back(r);}
   }
 }
 auto valid=[](R r,R s){
   for(int i=0;i<5;i++){
      int m=popcount(r.b[i])+popcount(s.b[i]);
      int q=85-m-popcount(r.a[i])-popcount(s.a[i]);
      if(q<38||q>44||m>25)return false;
   }return true;
 };
 auto put=[&](R r,R s,U holes){
    Key z;int i=0;for(G g:{r.a,s.a,r.b,s.b})for(U u:g)z[i++]=u;
    z[20]=holes;z[21]=r.sel&s.sel;z[22]=r.sel;z[23]=s.sel;
    if(!target.count(z))throw runtime_error("missing physical row");
    seen.insert(z);
 };
 map<G,set<pair<G,U>>> lifts;
 for(auto r:Q){lifts[r.a];lifts[r.b];}
 unsigned long long trials=0,maskok=0,clive=0,llive=0,hlive=0;
 for(int j=0;j<(int)P.size();j++){
   R b=P[j];vector<int> lower;
   for(int i=0;i<=j;i++)if(count(P[i].b)+count(b.b)<=107 &&
      popcount(P[i].sel)+popcount(b.sel)<=46)lower.push_back(i);
   for(auto&m:group){
     G c=m.map(b.b);auto it=lifts.find(c);if(lower.empty()&&it==lifts.end())continue;
     R s={m.map(b.a),c,m.move(b.sel)};
     if(it!=lifts.end())it->second.insert({s.a,s.sel});
     for(int i:lower){
       trials++;R r=P[i];if(!valid(r,s))continue;
       maskok++;Join C(r.b,s.b);if(!C.feasible(~0u,23))continue;clive++;
       Join A(r.a,s.a);if(!C.feasible(~0u,23,&A,r.sel&s.sel))continue;
       llive++;put(r,s,0);
     }
   }
 }
 int distinctLow=seen.size();
 for(auto q:Q)for(auto [a,u]:lifts[q.a])for(auto[b,v]:lifts[q.b]){
   R r={a,q.a,u},s={b,q.b,v};
   if(popcount(u)+popcount(v)>46||!valid(r,s)||!Join(a,b).feasible(~(u&v&q.sel),13))continue;
   hlive++;put(r,s,~q.sel);
 }
 cout<<P.size()<<" "<<Q.size()<<" "<<trials<<" "<<maskok<<" "<<clive<<" "<<llive<<" "<<hlive<<" "<<distinctLow<<" "<<seen.size()<<" "<<target.size()<<"\n";
}
