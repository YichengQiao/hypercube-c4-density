// Input the unconstrained full common graph. Each packed core consists
// of sites which can be jointly exposed, one in each alternating tree.
vector<W> forest(const A &a){
 Match m(a);int slack=27-m.n;assert(slack>=1&&slack<=2);
 int mate[64];fill(mate,mate+64,-1);W near[64]={};
 for(int i=0;i<32;i++){
   if(~m.Lfree>>i&1){int j=32+m.to[i];mate[i]=j;mate[j]=i;}
   near[i]=W(a[i])<<32;for(U v=a[i];v;v&=v-1)near[32+countr_zero(v)]|=1ull<<i;
 }
 W unused=~0ull;vector<W> trees;
 for(int i=0;i<64;i++)if(mate[i]<0){trees.push_back(1ull<<i);unused^=1ull<<i;}
 for(bool go=true;go;){
   go=false;
   for(auto&t:trees){
       W opts=0;for(W z=t;z;z&=z-1)opts|=near[countr_zero(z)];
       if(opts&unused){
          int v=countr_zero(opts&unused);
          assert(mate[v]>=0);
          W y=1ull<<mate[v];assert(unused&y);t|=y;unused^=y|(1ull<<v);go=true;
       }
   }
 }
 sort(trees.begin(),trees.end(),[](W x,W y){return pair(popcount(x),x)>pair(popcount(y),y);});
 int k=slack==1?3:5;W all=0;vector<W>groups(k),out;
 for(W t:trees){
    *min_element(groups.begin(),groups.end(),[](W a,W b){return popcount(a)<popcount(b);})|=t;all|=t;
 }
 for(int i=0;i<k;i++){
    if(slack==1)out.push_back(all^groups[i]);
    else for(int j=0;j<i;j++)out.push_back(all^groups[i]^groups[j]);
 }
 return out;
}
#include <immintrin.h>
G induce(W x){
 G g;
 for(int i=0;i<6;i++){
   int s=1<<i;W mask=~0ull/((1ull<<s)+1);g[i]=_pext_u64(x&(x>>s),mask);
 }
 return g;
}
bool nonzero(G x){return !!(x[0]|x[1]|x[2]|x[3]|x[4]|x[5]);}

