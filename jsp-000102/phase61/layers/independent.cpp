// Independent numeric lower bound for each relative placement. One 52-edge
// common matching is sufficient; write a scalar Kuhn matcher for rare failures.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;using B=array<U,7>;using Perm=array<int,7>;
const U mask[]={0x5555555555555555ULL,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};
inline U flip(U s,int i){if(i==6)return s;int n=1<<i;return ((s&mask[i])<<n)|((s&~mask[i])>>n);}
struct Checker{
 long long first=0,second=0,scalar=0;
 bool augment(int x,const B& b,U& seen,array<int,64>& mate){
     for(int i=0;i<7;i++)if(b[i]>>x&1){
        int y=x^((1<<i)&63);U bit=U(1)<<y;
        if(bit&seen)continue;seen|=bit;
        if(mate[y]<0||augment(mate[y],b,seen,mate)){mate[y]=x;return true;}
     }
     return false;
 }
 bool show(const B& a,const B& bb){
     B c{};U l=0,r=0;
     for(int z=0;z<7;z++){
        int i=(2*z+3)%7;c[i]=a[i]&bb[i];
        U g=c[i]&~l&~flip(r,i);l|=g;r|=flip(g,i);
     }
     if(popcount(l)>=52){first++;return true;}
     l=r=0;
     for(int z=0;z<7;z++){int i=(4*z+1)%7;U g=c[i]&~l&~flip(r,i);l|=g;r|=flip(g,i);}
     if(popcount(l)>=52){second++;return true;}
     scalar++;array<int,64> mate;mate.fill(-1);
     int n=0;
     for(int x=0;x<64;x++){
        U seen=0;if(augment(x,c,seen,mate)&&++n==52)return true;
     }
     return false;
 }
};
int main(){
 int n;cin>>n;vector<B>a(n);vector<int> e(n);
 for(int i=0;i<n;i++){cin>>e[i];int total=0;for(auto& z:a[i]){cin>>z;total+=popcount(z);}assert(total==e[i]);}
 array<int,3> u{3,4,5},v{0,1,2};
 long long total=0,axes=0;Checker g;
 do{do{
    Perm p{u[0],u[1],u[2],v[0],v[1],v[2],6};axes++;
    array<int,64> mp{};
    for(int x=0;x<128;x++)if(popcount(unsigned(x))%2==0){
        int w=0;for(int i=0;i<7;i++)if(x>>i&1)w|=1<<p[i];mp[x&63]=w&63;
    }
    for(int i=0;i<n;i++){
        if(e[i]>299)continue;B im{};
        for(int d=0;d<7;d++)for(U q=a[i][d];q;q&=q-1)im[p[d]]|=U(1)<<mp[countr_zero(q)];
        // All 128 translates of the moving first layer, directly from the bit value.
        array<B,128> images{};
        for(int t=0;t<128;t++)for(int d=0;d<7;d++){
            U w=im[d];int toggles=(t&63)^((popcount(unsigned(t))&1)?(1<<d)&63:0);
            for(int k=0;k<6;k++)if(toggles>>k&1)w=flip(w,k);
            images[t][d]=w;
        }
        for(int j=0;j<n;j++)if(e[i]+e[j]==598&&(e[i]!=e[j]||i<=j)){
            for(auto& img:images){total++;if(!g.show(img,a[j])){cerr<<"bad "<<i<<' '<<j<<'\n';return 1;}}
        }
    }
 }while(next_permutation(v.begin(),v.end()));}while(next_permutation(u.begin(),u.end()));
 assert(axes==36&&g.first+g.second+g.scalar==total);
 cout<<total<<' '<<g.first<<' '<<g.second<<' '<<g.scalar<<'\n';
 return 0;
}
