#define COARSE_ONLY
#include "coarse.cpp"
uint16_t to[5][65536];
struct Pack{G g;int n;};
Pack pack(G g){auto z=g;for(int i=0;i<5;i++)z[i]=to[i][g[i]];return {z,size5(g)};}
template<int d> M flip(M v){
 if constexpr(d==0)return v;
 else{
    constexpr int s=1<<(d-1);
    constexpr unsigned l=65535u/((1u<<s)+1);
    return ((v&l)<<s)|((v&~l)>>s);}
}
template<int d>void grow(M &a,M &b,G h){
   M z=h[d]&~a&~flip<d>(b);a|=z;b|=flip<d>(z);
}
int cap(Pack a,Pack b){
 int s=a.n+b.n+32;G h;for(int i=0;i<5;i++)h[i]=a.g[i]&b.g[i];
 M x=0,y=0;
 #define F(d) grow<d>(x,y,h)
 F(0);F(1);F(2);F(3);F(4);if(s-popcount(x)<130)return 0;
 x=y=0;F(4);F(3);F(2);F(1);F(0);if(s-popcount(x)<130)return 0;
 #undef F
 M neigh[16]={},seen;int mate[16];fill_n(mate,16,-1);
 for(int d=0;d<5;d++)for(M v=h[d];v;v&=v-1){
    int i=countr_zero(v);neigh[i]|=1u<<(i^((1<<d)>>1));}
 auto aug=[&](auto&self,int i)->bool{
  while(neigh[i]&~seen){int k=countr_zero(neigh[i]&~seen);seen|=1u<<k;
     if(mate[k]<0||self(self,mate[k])){mate[k]=i;return true;}}
  return false;
 };
 for(int i=0;i<16;i++){seen=0;if(aug(aug,i)&&--s<130)return 0;}
 return s;
}
struct Entry{int id;M dh,bh;G x,y;Pack a,b;};
int main(){
 for(int d=0;d<5;d++)for(M v=1;v<65536;v++){
    int x=ins(countr_zero(v),d);if(popcount(M(x))&1)x^=1<<d;
    to[d][v]=to[d][v&(v-1)]|(1u<<(x>>1));}
 map<V,vector<Entry>>book;int n;cin>>n;
 while(n--){
    int i,j;M d,h;G x,y;V q;cin>>i>>j>>d>>h;
    for(auto&b:q)cin>>b;for(auto &b:x)cin>>b;for(auto&b:y)cin>>b;
    if(size5(x)+size5(y)>106)book[q].push_back({i,d,h,x,y,pack(x),pack(y)});
 }
 int id;map<tuple<G,G,V>,vector<int>>requests;
 while(cin>>id){
    array<G,4>g;for(auto&v:g)for(auto&x:v)cin>>x;M holes,block,a,b;cin>>holes>>block>>a>>b;
    if(popcount(a)+popcount(b)!=45)continue;
    V q;for(int i=0;i<5;i++){q[i]=85;for(auto&u:g)q[i]-=popcount(u[i]);}
    requests[{g[0],g[1],q}].push_back(id);
 }
 V p={0,1,2,3,4};do{for(int t=0;t<32;t++)K.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()));
 long count=0,rem=0;
 for(auto &[query,ids]:requests){
    auto [x,y,q]=query;
    for(int t=0;t<3840;t++){
       auto &m=K[t];V qq;for(int j=0;j<5;j++)qq[m.p[j]]=q[j];
       auto it=book.find(qq);if(it==book.end())continue;
       Pack a=pack(m.move(x)),b=pack(m.move(y));
       for(int sw=0;sw<2;sw++,swap(a,b))for(auto &r:it->second){
         count+=ids.size();int n=cap(a,r.a);if(!n)continue;
         int h=cap(b,r.b);if(n+h<262)continue;
         for(int id:ids){rem++;cout<<id<<" "<<r.id<<" "<<t<<" "<<sw<<" "<<n+h<<"\n";}
       }
    }
 }
 cerr<<count<<" "<<rem<<endl;
}
