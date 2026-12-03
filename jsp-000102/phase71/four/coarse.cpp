#include "full.cpp"
using W=uint64_t;
struct G6{
 W m[64]={};
 void add(int u,int v){if(popcount((unsigned)u)&1)swap(u,v);m[u]|=W(1)<<v;}
 int match()const{
  int mate[64],n=0;fill_n(mate,64,-1);W seen;
  auto aug=[&](auto&self,int x)->bool{
    while(m[x]&~seen){int y=countr_zero(m[x]&~seen);seen|=1ull<<y;
       if(mate[y]<0||self(self,mate[y])){mate[y]=x;return true;}}
    return false;};
  for(int i=0;i<64;i++)if(m[i]){seen=0;n+=aug(aug,i);}
  return n;
 }
};
using Key=tuple<G,G,M>;
#ifndef COARSE_ONLY
int main(){
 vector<M> pats;for(M h=15;h<=0xf0000000u;){
   M x=h&-h,y=h+x;bool ok=true;
   for(M a=h;a;a&=a-1)for(M b=a&(a-1);b;b&=b-1)if(popcount(countr_zero(a)^(unsigned)countr_zero(b))<3)ok=false;
   if(ok)pats.push_back(h);
   if(!y)break;h=y|(((y^h)>>2)/x);
 }
 cerr<<pats.size()<<" hole sets\n";
 map<Key,vector<int>> T;int i;while(cin>>i){
    array<G,4>g;for(auto&v:g)for(auto&x:v)cin>>x;
    M w,block,z,y;cin>>w>>block>>z>>y;
    if(85-popcount(z)-popcount(y)!=40)continue;
    Edges A(g[0],g[1]),C(g[2],g[3]);
    auto cross=[&](M H){
      if(A.enough(~(block&H),13))T[{g[2],g[3],~H}].push_back(i);
    };
    if(w)cross(~w);else choose(C,~0u,23,0,cross);
 }
 map<int,int>cnt;
 for(auto&[key,idx]:T){
   auto [a,b,u]=key;int n=size5(a)+size5(b);
   // bound using disjoint hole stars and doubled slots
   M doublet=0;for(int d=0;d<5;d++)for(M t=a[d]&b[d];t;t&=t-1){
     int k=ins(countr_zero(t),d);doublet|=1u<<k;doublet|=1u<<(k+(1<<d));}
   for(M p:pats){
     if(45-2*popcount(doublet&p)<146-n)continue;
     G6 g;for(int i=0;i<32;i++)if(!((u|p)>>i&1))g.add(i,i+32);
     for(M v=p;v;v&=v-1){int x=countr_zero(v);
       for(int d=0;d<5;d++){int y=x^(1<<d);
         if(a[d]>>del(x,d)&1)g.add(x,y);
         if(b[d]>>del(x,d)&1)g.add(x+32,y+32);}
     }
     if(g.match()>n-82)continue;
     cnt[n]++;
     cout<<u<<" "<<p;
     for(auto w:{a,b})for(M val:w)cout<<" "<<val;
     for(int i:idx)cout<<" "<<i;cout<<"\n";
   }
 }
 cerr<<T.size()<<" unique C\n";for(auto [n,c]:cnt)cerr<<n<<" "<<c<<endl;
}

#endif
