#include <immintrin.h>
struct Block{
 Graph g[16];
 __m256i t[16];
 void setup(){for(int j=0;j<16;j++){
  uint16_t a[16];for(int i=0;i<16;i++)a[i]=g[i][j];
  t[j]=_mm256_loadu_si256((__m256i*)a);
 }}
 int go(const Graph&n,int best)const{
    __m256i u=_mm256_set1_epi16(-1);
    for(int j=0;j<16;j++){
      __m256i v=t[j]&u&_mm256_set1_epi16(n[j]);
      u^=v&_mm256_sub_epi16(_mm256_setzero_si256(),v);
    }
    // nibble popcount
    auto tab=_mm256_broadcastsi128_si256(_mm_setr_epi8(0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4));
    auto f=_mm256_set1_epi8(15);
    u=_mm256_add_epi8(_mm256_shuffle_epi8(tab,u&f),_mm256_shuffle_epi8(tab,_mm256_srli_epi16(u,4)&f));
    u=_mm256_maddubs_epi16(u,_mm256_set1_epi8(1));
    U v=_mm256_movemask_epi8(_mm256_cmpgt_epi16(u,_mm256_set1_epi16(best-16)));
    for(v&=0x55555555;v;v&=v-1)best=max(best,bound(n,g[countr_zero(v)/2]));
    return best;
 }
};
int main(int ac,char**av){
 V p{0,1,2,3,4};do{for(int k=0;k<32;k++)ops.emplace_back(p,k);}while(next_permutation(p.begin(),p.end()-1));
 gap=atoi(av[1]);
 for(U h=1;h<65536;h++)if(popcount(h)>=2&&popcount(h)<=4)lessChart(h);
 map<V,vector<Graph>>B;
 for(auto&g:small){
     V q=spec(g),s=q;sort(s.begin(),s.begin()+4);
     for(int j=0;j<768;j+=32)if(spec(ops[j].apply(g))==s){
         B[s].push_back(graph(ops[j].apply(g)));break;
     }
 }
 map<G,map<V,int>>R;
 G F;V q;
 while(cin>>F[0]){
    for(int j=1;j<5;j++)cin>>F[j];
    for(auto&v:q)cin>>v;
    int m;cin>>m;R[F][q]=m;
 }
 int count=0;
 for(auto &[F,prof]:R){
    if(ac>=3&&++count>atoi(av[2]))break;
    vector<Block>K(48);
    for(int j=0;j<768;j++)K[j/16].g[j%16]=graph(ops[j].apply(F));
    for(auto&v:K)v.setup();
    for(auto [q,m]:prof){
       V s=q;sort(s.begin(),s.begin()+4);
       int best=0;
       for(int j=0;j<48&&best<m;j++){
           bool ok=true;
           for(int i=0;i<5;i++)if(s[ops[16*j].p[i]]!=q[i])ok=false;
           if(ok)for(const Graph&N:B.at(s)){
               best=K[j].go(N,best);if(best>=m)break;
           }
       }
       assert(best&&best<=m);
       for(auto t:F)cout<<t<<" ";for(auto t:q)cout<<t<<" ";cout<<best<<"\n";
    }
    cout.flush();
 }
}
