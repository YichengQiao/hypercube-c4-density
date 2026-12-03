"""An AVX2 variant of the host-only filter to accelerate the largest sector."""
from generate import *
def build(d,g):
 src=(d/'scan.cpp').read_text().replace('struct Filter{','#include <immintrin.h>\nstruct Filter{')
 src=src.replace(' Filter(const Data&bank,const char*):b(bank){}',r'''
 using V=unsigned __attribute__((vector_size(32)));
 struct Many{V w[6];};
 vector<Many> stream;
 Filter(const Data&bank,const char*):b(bank){
    assert(!(b.b.size()%8));
    stream.resize(b.b.size()/8);
    for(int i=0;i<b.b.size();i++)for(int u=0;u<6;u++)stream[i/8].w[u][i%8]=b.b[i][u];
 }
 template<int k>static V flip(V x){
    if constexpr(k==5)return x;
    else if constexpr(k==4)return (V)_mm256_shufflelo_epi16(_mm256_shufflehi_epi16((__m256i)x,0xb1),0xb1);
    else {
      constexpr int y=1<<k;constexpr U bits=0xffffffffu/(1+(1u<<y));
      return ((x&bits)<<y)|((x>>y)&bits);
    }
 }
 template<int d>static void step(V&x,V&y,Many p){
    V a=x&p.w[d]&flip<d>(y);x^=a;y^=flip<d>(a);
 }
 template<int...d>static unsigned go(Many q,int k){
    V free=~V{},y=free;
    (step<d>(free,y,q),...);
    auto t=_mm256_broadcastsi128_si256(_mm_setr_epi8(0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4));
    auto a=_mm256_shuffle_epi8(t,(__m256i)(free&0x0f0f0f0fu));
    auto b=_mm256_shuffle_epi8(t,(__m256i)((free>>4)&0x0f0f0f0fu));
    auto v=_mm256_add_epi8(a,b);
    auto z=_mm256_maddubs_epi16(v,_mm256_set1_epi8(1));
    auto m=_mm256_madd_epi16(z,_mm256_set1_epi16(1));
    return _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(m,_mm256_set1_epi32(31-k))));
 }
''')
 src=src.replace('for(int j=a.lo;j<a.hi;j++){',r'''
       assert(!(a.lo%8)&&!(a.hi%8));
       for(int begin=a.lo;begin<a.hi;begin+=8){
           Many q=stream[begin/8];
           for(int p=0;p<6;p++)q.w[p]&=a.q[p];
           U mask=go<5,1,3,2,0,4>(q,k);
           if(mask)mask&=go<4,0,2,3,1,5>(q,k);
           for(U pick=mask;pick;pick&=pick-1){
              int j=begin+countr_zero(pick);
''').replace('consume(i,j);','consume(i,j);\n         }')
 subprocess.run(['g++','-std=c++20','-march=native','-I'+str(g),'-O3','-x','c++','-','-o',str(d/'simd')],input=src.encode(),check=True)
if __name__=='__main__':build(*map(Path,sys.argv[1:3]))

