// Same deterministic bipartite matching decisions as tickets.bound.
// Indexed by actual vertex labels. Two sides of 64 vertices are at offsets 0,64.
#include <bits/stdc++.h>
using namespace std;
using B=__uint128_t;
using G=array<B,128>;
B bit(int i){return B(1)<<i;}
int pc(B g){return __builtin_popcountll(g)+__builtin_popcountll(g>>64);}
int first(B g){assert(g);return uint64_t(g)?__builtin_ctzll(g):64+__builtin_ctzll(g>>64);}
void edge(G &a,int u,int v){a[u]^=bit(v);a[v]^=bit(u);}
pair<int,B> match(const G&g,B v,int seed=0){
 int t[128];fill(begin(t),end(t),-1);
 B seen,free=v;int count=0;
 auto take=[&](auto &&take,int x)->bool{
   for(B ys=g[x]&v&~seen;ys;ys&=~seen){
    int y=first(ys);seen|=bit(y);
    if(t[y]<0||take(take,t[y])){
       t[y]=x;free &= ~(bit(y)|bit(x)); return true;
    }
   }
   return false;
 };
 for(int i=0;i<128;i++){
   int x=i^seed;if(pc(x)%2 || !(v&bit(x)) || !g[x])continue;
   seen=0;count+=take(take,x);
 }
 assert(pc(free)+2*count==pc(v));return {count,free};
}
struct Solver{
 G near{},far{},both{},same[2]{},links[2]{};
 B U=bit(64)-1,H{},pool[2]{};
 long nodes=0;
 void read(uint64_t h){
   H=(~B(h))&U;assert(pc(H)==51);
   uint64_t mark=0;
   for(B q=H;q;q&=q-1){
     int v=first(q);edge(near,v,v+64);
     mark|=1ULL<<((v&31)+32*(1-pc(v)%2));
   }
   for(int r=0;r<2;r++){
     if(r){uint64_t o;cin>>o;assert(o==mark);}
     for(int s=0;s<2;s++)for(int d=0;d<6;d++){
       unsigned m;cin>>m;assert(cin);
       while(m){
         int x=__builtin_ctz(m),u=r? x+32*(1-pc(x)%2): x+((x>>d)<<d);
         u+=64*s;edge(r?far:near,u,u^(1<<d));m&=m-1;
       }
     }
   }
   for(int i=0;i<64;i++){
     same[0][i]=near[i]&far[i];
     same[1][i]=(near[64+i]&far[64+i])>>64;
     both[i]=far[i]&(far[i+64]>>64);
   }
 }
 bool ok(){
   for(int s:{0,63,48,12,22}){
     auto [a,X]=match(same[0],U,s);auto [b,Y]=match(same[1],U,s);
     if(a+b>43)return false;
     B z=U&~(X&Y&H);
     if(43-a-b+pc(z)-match(both,z).first<37)return false;
   }
   return true;
 }
 void add(int k,int v){edge(same[v/64],v%64,(v%64)+(16<<k));}
 bool go(array<B,2>L,array<int,2> n){
   nodes++;
   int pos=-1,K=-1,mincost=129;
   for(int k=0;k<2;k++){
     if(pc(L[k])-match(links[k],L[k]).first<n[k])return false;
     if(!n[k])continue;
     for(B m=L[k]&pool[k];m;m&=m-1){
       int v=first(m),a=pc(links[k][v]&L[k]);
       if(a<mincost)mincost=a,pos=v,K=k;
     }
   }
   if(pos<0)return true;
   L[K]^=bit(pos);
   if(go(L,n))return true;
   L[K]&=~links[K][pos];n[K]--;add(K,pos);
   bool r=ok()&&go(L,n);add(K,pos);return r;
 }
 void run(){
   if(!ok()){cout<<"[\"initial\"]\n";return;}
   array<B,2>L{};array<int,2>n{};
   cout<<"[";
   for(int k=0;k<2;k++){
     int t=16<<k,m=38+2*k;B C=0;
     for(int v=0;v<128;v++)if(!(v&t)){
       L[k]|=bit(v);if(near[v]&bit(v+t))C|=bit(v);
       if(far[v]&bit(v+t))pool[k]|=bit(v);
     }
     n[k]=m-pc(C);assert(n[k]>=0);
     if(!n[k]){L[k]=0;continue;}
     for(B b=L[k];b;b&=b-1){
       int v=first(b);links[k][v]=L[k]&near[v]&(near[v+t]>>t);
     }
     L[k]&=~C;
     for(B b=C;b;b&=b-1)L[k]&=~links[k][first(b)];
     for(B b=L[k]&pool[k];b;b&=b-1){
       int v=first(b);add(k,v);if(!ok())L[k]^=bit(v);add(k,v);
     }
     int top=pc(C)+pc(L[k])-match(links[k],L[k]).first;
     cout<<"["<<m<<","<<top<<"]";
     if(top<m){cout<<"]\n";return;}
     cout<<",";
   }
   cout<<"[\""<<(go(L,n)?"pending":"nodes")<<"\","<<nodes<<"]]\n";
 }
};
int main(){ios::sync_with_stdio(false);cin.tie(0);uint64_t h;
 while(cin>>h){Solver a;a.read(h);a.run();}}
