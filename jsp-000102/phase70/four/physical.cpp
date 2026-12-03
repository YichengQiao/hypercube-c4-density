#include<bits/stdc++.h>
using namespace std;
using G=array<uint16_t,5>;
using V=array<int,5>;
V spec(G g){V a;for(int i=0;i<5;i++)a[i]=popcount(g[i]);return a;}
int sum(V a){return accumulate(a.begin(),a.end(),0);}
struct R {array<G,2> g;unsigned holes;};
struct hashg{size_t operator()(G const& x)const{size_t r=0;for(auto c:x)r=r*1000003+c;return r;}};
int del(int x,int i){return (x&((1<<i)-1))|((x>>(i+1))<<i);}
int ins(int x,int i){return (x&((1<<i)-1))|((x>>i)<<(i+1));}
struct iso {
 V p;int tr;
 array<array<uint16_t,512>,5> table;
 iso(V P,int t):p(P),tr(t){
  for(int d=0;d<5;d++)for(int h=0;h<2;h++){
   auto l=table[d].data()+256*h;l[0]=0;
   for(int k=0;k<8;k++){
     int x=ins(8*h+k,d),y=tr;for(int i=0;i<5;i++)y^=((x>>i)&1)<<p[i];
     for(int j=0;j<1<<k;j++)l[j+(1<<k)]=l[j]|1<<del(y,p[d]);
   }
  }
 }
 G move(G g)const{
   G y;for(int d=0;d<5;d++)y[p[d]]=table[d][g[d]&255]|table[d][256+(g[d]>>8)];
   return y;
 }
};
int main(int argc,char**argv){
 V p={0,1,2,3,4};vector<iso>K;K.reserve(3840);
 do{for(int t=0;t<32;t++)K.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()));
 int n;vector<R>B,F;
 unordered_map<G,set<G>,hashg> E;
 while(cin>>n){
  unsigned s[6];for(auto &x:s)cin>>x;
  for(int h=0;h<6;h++){
   if(n==131&&popcount(s[h])!=24)continue;
   R r={};r.holes=~s[h];
   for(int d=0;d<6;d++)if(d!=h){
     int bit=h-(d<h);
     for(int x=0;x<32;x++)if((s[d]>>x)&1)r.g[(x>>bit)&1][d-(h<d)]|=1<<del(x,bit);
   }
   if(popcount(s[h])==24){
    B.push_back(r); E[r.g[0]];E[r.g[1]];
   }
   if(n==132){
    for(int i=0;i<2;i++){
      if(sum(spec(r.g[0]))>=54)F.push_back(r);swap(r.g[0],r.g[1]);
    }
   }
  }
 }
 for(const iso &m:K)for(R r:F){
   auto it=E.find(m.move(r.g[1]));if(it!=E.end())it->second.insert(m.move(r.g[0]));
 }
 int top=0;long long z=0,l=0,mx=0;
 map<array<G,2>,vector<R>> boards;
 for(auto r:B){
    long long t=E[r.g[0]].size()*E[r.g[1]].size(); z+=t;l+=!!t;mx=max(mx,t);
    for(G x:E[r.g[0]])for(G y:E[r.g[1]]){
      if(sum(spec(x))+sum(spec(y))<110)continue;
      boards[{x,y}].push_back(r);
      if(argc>1)continue;
      cout<<r.holes;
      for(auto g:{x,y,r.g[0],r.g[1]})for(auto m:g)cout<<' '<<m;
      cout<<'\n';
    }
 }
 cerr<<B.size()<<" "<<F.size()<<" "<<E.size()<<" combos "<<l<<" "<<z<<" "<<mx<<endl;
 if(argc==1)return 0;
 set<vector<unsigned>> ans;
 for(auto &[a,pr]:boards)for(auto &m:K){
   array<G,2> h={m.move(a[0]),m.move(a[1])};
   for(int sw=0;sw<=1;sw++,swap(h[0],h[1])){
     auto it=boards.find(h);if(it==boards.end())continue;
     for(R q:pr)for(R r:it->second){
       G x=m.move(q.g[sw]),y=m.move(q.g[1-sw]);V v;bool ok=true;
       int e=sum(spec(h[0]))+sum(spec(h[1]));
       if(e+sum(spec(x))+sum(spec(y))<218 || e+sum(spec(r.g[0]))+sum(spec(r.g[1]))<218)continue;
       for(int d=0;d<5;d++){
         v[d]=85;for(G w:{h[0],h[1],r.g[0],r.g[1],x,y})v[d]-=popcount(w[d]);
         if(v[d]>20 || v[d]+popcount(x[d])+popcount(y[d])<38 || v[d]+popcount(r.g[0][d])+popcount(r.g[1][d])<38)ok=false;
       }
       if(!ok)continue;
       unsigned sh=0;
       for(unsigned w=q.holes;w;w&=w-1){
         int u=countr_zero(w),a=m.tr;for(int d=0;d<5;d++)a^=((u>>d)&1)<<m.p[d];sh|=1u<<a;}
       vector<unsigned>s={r.holes,sh};
       for(auto g:{h[0],h[1],r.g[0],r.g[1],x,y})s.insert(s.end(),g.begin(),g.end());
       ans.insert(s);
     }
   }
 }
 cerr<<ans.size()<<endl;for(auto &s:ans){for(unsigned x:s)cout<<x<<" ";cout<<"\n";}
}
