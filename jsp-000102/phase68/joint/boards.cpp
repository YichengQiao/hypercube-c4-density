// Normalize the smaller hole half modulo the five-cube isometry group, keep the
// larger half in every physical placement, and allow all five axis orders of a spectrum.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <immintrin.h>
#include <unordered_set>
#include <tuple>
#include <vector>
using U=uint32_t;using W=uint64_t;using V=std::array<int,6>;
struct Board{U bits;int k,cap;};
int q4[65536],q3[256],q2[16],q1[4];
U halves[10];W fiber[64][32];std::vector<int> relevant,qs;
std::vector<Board> db[8];int gen[5][32];
std::vector<U> group(U x){
 std::unordered_set<U> S{x};std::vector<U> Q{x};
 for(size_t i=0;i<Q.size();i++)for(int k=0;k<5;k++){
    U a=0;for(U t=Q[i];t;t&=t-1)a|=U(1)<<gen[k][std::countr_zero(t)];
    if(S.insert(a).second)Q.push_back(a);
 }
 return Q;
}
struct Target{std::vector<std::array<int,64>> perm;int need,min;W cand=0, projected=0;W sample=0;};
int main(){
 for(int* tbl:{q1,q2,q3,q4}){
    const int n=tbl==q1?4:tbl==q2?16:tbl==q3?256:65536;
    for(int j=0;j<n;j++)if(scanf("%d",tbl+j)!=1)return 2;
 }
 for(int i=0;i<5;i++)for(int x=0;x<32;x++){
    halves[2*i+(x>>i&1)]|=U(1)<<x;
    gen[i][x]=i==4?x^1:(((x>>i)^(x>>(i+1)))&1)?(x^(3<<i)):x;
 }
 for(int b=1;b<64;b++)if(std::popcount((unsigned)b)<=4){
   relevant.push_back(b);if(std::popcount((unsigned)b)==4)qs.push_back(b);
   for(int x=0;x<64;x++)fiber[b][_pext_u32(x,63^b)]|=W(1)<<x;
 }
 int nt;if(scanf("%d",&nt)!=1)return 2;std::vector<Target> target(nt);
 for(auto& q:target){
    V E;for(int &a:E)if(scanf("%d",&a)!=1)return 2;
    std::sort(E.begin(),E.end(),std::greater<int>());
    q.need=E[0]+E[1]+E[2]+E[3]+E[4];q.min=E[5];
    std::sort(E.begin(),E.end()-1);
    do{std::array<int,64> z{};for(int b:relevant)for(int j=0;j<6;j++)if(b>>j&1)z[b]+=E[j];q.perm.push_back(z);}
    while(std::next_permutation(E.begin(),E.end()-1));
 }
 for(int k=4;k<=7;k++){
    W m=(W(1)<<k)-1;
    while(m<(W(1)<<32)){
      int s=0;for(U z:halves)s+=q4[_pext_u32(m,z)];
      int cap=std::min({s/4,80+5*k,(k<=6?98:100)+k});
      if((k==4&&cap>=98)||(k==5&&cap>=101)||(k==6&&cap>=103)||(k==7&&cap>=105))
        db[k].push_back({(U)m,k,cap});
      W l=m&-m,t=m+l;m=t+(((t^m)/l)>>2);
    }
 }
 int count=0;
 for(int k:{4,5}){
   std::unordered_set<U> seen;
   for(auto a:db[k]){
     if(seen.count(a.bits))continue;
     for(U w:group(a.bits))seen.insert(w);
     count++;
     for(auto b:db[11-k]){
       int C=a.cap+b.cap;if(C<205)continue;
       W word=a.bits|(W(b.bits)<<32);std::array<int,64> cap{};
       int ces=0;
       for(int m:qs){
         int s=0;for(int j=0;j<4;j++)s+=q4[_pext_u64(word,fiber[m][j])];cap[m]=s;ces+=s;
       }
       for(auto& q:target){
         if(C<q.need)continue;q.cand++;
         if(ces<10*(q.need+q.min))continue;
         bool survivor=false;
         for(auto& z:q.perm){
           bool good=true;for(int m:qs)if(cap[m]<z[m]){good=false;break;}
           if(!good)continue;
           for(int m:relevant)if(cap[m]==0){
             auto n=std::popcount((unsigned)m);auto T=n==1?q1:n==2?q2:q3;
             int sum=0;for(int j=0;j<(1<<(6-n));j++)sum+=T[_pext_u64(word,fiber[m][j])];cap[m]=sum;
           }
           for(int m:relevant)if(cap[m]<z[m]){good=false;break;}
           if(good){
             survivor=true;
             fprintf(stderr,"%d %llu",(int)(&q-&target[0]),(unsigned long long)word);
             for(int i=0;i<6;i++)fprintf(stderr," %d",z[1<<i]);
             fputc('\n',stderr);
           }
         }
         if(survivor){q.projected++;if(q.sample==0)q.sample=word;}
       }
     }
   }
 }
 printf("small_representatives %d\n",count);
 for(auto&q:target)printf("%d %d %llu %llu %llu\n",q.need,q.min,(unsigned long long)q.cand,(unsigned long long)q.projected,(unsigned long long)q.sample);
}

