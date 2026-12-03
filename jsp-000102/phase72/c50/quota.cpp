// Enforce compatible integer directional vectors on both halves of every cut.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <immintrin.h>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using M=uint32_t;using W=uint64_t;
using Vec=std::array<int,5>;using Caps=std::array<int,32>;
int price[5][65536];std::vector<M> face[32];W sub[6][2];M swaplo[5],stay[5];
std::unordered_set<W> top[2];
W key(M m,const Vec &v){W x=m;for(int i=0;i<5;i++)x|=W(v[i])<<(32+5*i);return x;}
void add_high(int which,M m,Vec v){
 W word=key(m,v);if(top[which].contains(word))return;
 std::vector<W> q{word};top[which].insert(word);
 for(size_t t=0;t<q.size();t++){
   W z=q[t];M b=M(z);Vec e;for(int j=0;j<5;j++)e[j]=(z>>(32+5*j))&31;
   for(int i=0;i<5;i++){
     int shift=i==4?1:(1<<i);
     M a=(b&stay[i])|((b&swaplo[i])<<shift)|((b>>shift)&swaplo[i]);
     auto d=e;if(i!=4)std::swap(d[i],d[i+1]);W nxt=key(a,d);
     if(top[which].insert(nxt).second)q.push_back(nxt);
   }
 }
}
std::unordered_map<M,Caps> cache;
const int bound[]{80,85,90,95,100,101,104,107,108,109,110,111,112,112,112};
const Caps& table(M h){
 if(auto it=cache.find(h);it!=cache.end())return it->second;
 Caps c{};
 for(int s=1;s<31;s++)for(M w:face[s])c[s]+=price[std::popcount(unsigned(s))][_pext_u32(h,w)];
 int four=0;for(int i=0;i<5;i++)four+=c[31^(1<<i)];
 c[31]=std::min(four/4,bound[std::popcount(h)]);
 return cache.emplace(h,c).first->second;
}
bool high_ok(M h,const Vec& v,int total){
 int holes=std::popcount(h),e=total+32-holes;
 if(e>132)return false;
 if(e<131||holes>8)return true;
 if(holes<=6)return false;
 return top[e-131].contains(key(h,v));
}
struct Split{
 M a,b;const Caps&ca;const Caps&cb;Vec goal,lo{},hi{},chosen{};Caps req{},actual{};int achieved=0;
 bool search(int pos){
   if(pos==5){
      Vec other;for(int i=0;i<5;i++)other[i]=goal[i]-chosen[i];
      return high_ok(a,chosen,actual[31])&&high_ok(b,other,req[31]-actual[31]);
   }
   int d=1<<pos;
   for(int x=lo[pos];x<=hi[pos];x++){
     chosen[pos]=x;bool ok=true;
     for(int s=0;s<d;s++){
       int m=s+d,v=actual[s]+x;actual[m]=v;
       if(v>ca[m]||req[m]-v>cb[m]){ok=false;break;}
       // The other coordinates have finite individual bounds.
       if(v+actual_max(m)<req[31]-cb[31]){ok=false;break;}
     }
     if(ok&&search(pos+1))return true;
   }
   return false;
 }
 int actual_max(int m)const{int s=0;for(int i=0;i<5;i++)if(!(m>>i&1))s+=hi[i];return s;}
 bool allowed(){
   for(int i=0;i<5;i++){lo[i]=std::max(0,goal[i]-cb[1<<i]);hi[i]=std::min(goal[i],ca[1<<i]);}
   for(int m=1;m<32;m++){int i=std::countr_zero(unsigned(m));req[m]=req[m^(1<<i)]+goal[i];if(req[m]>ca[m]+cb[m])return false;}
   return search(0);
 }
};
int main(){
 for(int j=1;j<=4;j++)for(int u=0;u<(1<<(1<<j));u++)if(scanf("%d",price[j]+u)!=1)return 2;
 for(int i=0;i<5;i++)for(int x=0;x<32;x++){
   if(i==4){if(!(x&1))swaplo[i]|=M(1)<<x;}
   else if((x>>i&3)==1)swaplo[i]|=M(1)<<x;
   else if((x>>i&3)!=2)stay[i]|=M(1)<<x;
 }
 for(int j=0;j<2;j++){
    int n;if(scanf("%d",&n)!=1)return 2;
    for(int i=0;i<n;i++){unsigned m;Vec e;if(scanf("%u",&m)!=1)return 2;for(int &x:e)if(scanf("%d",&x)!=1)return 2;add_high(j,m,e);}
 }
 for(int m=1;m<31;m++)for(int b=0;b<32;b++)if(!(m&b)){
    M w=0;for(int x=0;x<32;x++)if((x&~m)==b)w|=M(1)<<x;face[m].push_back(w);
 }
 for(int i=0;i<6;i++)for(int x=0;x<64;x++)sub[i][(x>>i)&1]|=W(1)<<x;
 int n;if(scanf("%d",&n)!=1)return 2;
 for(int ix=0;ix<n;ix++){
    unsigned long long h;int e[6];if(scanf("%llu",&h)!=1)return 2;for(int &x:e)if(scanf("%d",&x)!=1)return 2;
    int fail=-1;
    for(int j=5;j>=0;j--){
        M a=_pext_u64(h,sub[j][0]),b=_pext_u64(h,sub[j][1]);
        Vec goal;for(int i=0,t=0;i<6;i++)if(i!=j)goal[t++]=e[i];
        const auto& ca=table(a);const auto& cb=table(b);
        Split split{a,b,ca,cb,goal};
        if(!split.allowed()){fail=j;break;}
    }
    if(fail<0)printf("%d\n",ix);
 }
 fprintf(stderr,"%zu %zu %zu\n",top[0].size(),top[1].size(),cache.size());
}


