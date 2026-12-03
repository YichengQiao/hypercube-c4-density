#define COARSE_ONLY
#include "coarse.cpp"
struct R6{G x,y;M holes;};
struct Near{M dh;R6 B;int size;};
struct Far{R6 A,C;M block;vector<pair<M,M>>bits;};
int test(G a,G b,M holes){
 G6 g;for(M s=~holes;s;s&=s-1){int i=countr_zero(s);g.add(i,i+32);}
 for(int d=0;d<5;d++)for(M w=a[d]|(M(b[d])<<16);w;w&=w-1){
  int x=ins(countr_zero(w),d);g.add(x,x^(1<<d));}
 return g.match();
}
G common(G x,G y){for(int d=0;d<5;d++)x[d]&=y[d];return x;}
int main(){
 vector<Near>b;int n;cin>>n;
 while(n--){int i,j;M dh,h;G x,y;V q;cin>>i>>j>>dh>>h;
    for(auto&u:q)cin>>u;for(auto &u:x)cin>>u;for(auto&u:y)cin>>u;
    b.push_back({dh,{x,y,h},size5(x)+size5(y)});}
 cin>>n;vector<Far>far;
 while(n--){
   int i;cin>>i;array<G,4>g;for(auto&v:g)for(auto&x:v)cin>>x;M holes,block,a,b;cin>>holes>>block>>a>>b;
   Far r={{g[0],g[1],0},{g[2],g[3],holes},block};
   if(popcount(a)+popcount(b)==45){
    Edges A(g[0],g[1]),C(g[2],g[3]);auto next=[&](M c){
      choose(A,~(block&c),13,0,[&](M d){r.bits.push_back({~c,~d});});
    };
    if(holes)next(~holes);else choose(C,~0u,23,0,next);}
    far.push_back(r);
 }
 V p={0,1,2,3,4};do{for(int t=0;t<32;t++)K.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()));
 long c1=0,c2=0,c3=0;int i,j,t,sw,k;
 while(cin>>i>>j>>t>>sw>>k){
    assert(k==262);
    auto&m=K[t];auto &a=far[i];auto v=b[j];G r={};
    for(int d=0;d<5;d++)for(M h=v.dh;h;h&=h-1)r[d]|=1u<<del(countr_zero(h),d);
    int C=size5(a.C.x)+size5(a.C.y);
    G x=m.move(a.A.x),y=m.move(a.A.y),c=m.move(a.C.x),d=m.move(a.C.y);
    if(sw)swap(x,y),swap(c,d);
    for(auto [ch,ah]:a.bits){
      c1++;
      if(test(common(c,r),common(d,r),v.dh|translate(m,ch))>C-84)continue;c2++;
      if(test(common(x,v.B.x),common(y,v.B.y),v.B.holes|translate(m,ah))>219-C+v.size-198)continue;
      c3++;cout<<i<<" "<<j<<" "<<t<<" "<<sw<<" "<<ch<<" "<<ah<<"\n";
    }
 }
 cerr<<c1<<" "<<c2<<" "<<c3<<endl;
}
