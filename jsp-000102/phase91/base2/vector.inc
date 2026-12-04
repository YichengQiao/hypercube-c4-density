// The first and last greedy matchings are computed in sixteen parallel lanes.
struct Batch{__m256i g[16];};
using PV=vector<Batch>;
size_t bytes=0;
unordered_map<const Pl*, shared_ptr<PV>> packed;
auto blocks=[&](const Pl*p,const Pl*e){
 auto i=packed.find(p);
 if(i!=packed.end())return i->second;
 int s=(e-p)/16;
 auto v=make_shared<PV>(s);
 for(int j=0;j<s;j++)for(int k=0;k<16;k++){
     uint16_t w[16];
     for(int l=0;l<16;l++)w[l]=p[16*j+l].g[k];
     (*v)[j].g[k]=_mm256_loadu_si256((__m256i*)w);
 }
 if(bytes+sizeof(Batch)*s>140000000){packed.clear();bytes=0;}
 packed.emplace(p,v);bytes+=s*sizeof(Batch)+128;
 return v;
};
auto accepted=[](const Batch&b,const Pl*u,int lo){
 auto val=[](__m256i x,int lo){
   const auto t=_mm256_broadcastsi128_si256(_mm_setr_epi8(0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4));
   const auto f=_mm256_set1_epi8(15);
   x=_mm256_add_epi8(_mm256_shuffle_epi8(t,x&f),_mm256_shuffle_epi8(t,_mm256_srli_epi16(x,4)&f));
   x=_mm256_maddubs_epi16(x,_mm256_set1_epi8(1));
   return _mm256_movemask_epi8(_mm256_cmpgt_epi16(x,_mm256_set1_epi16(lo-17)));
 };
 __m256i a=_mm256_set1_epi16(-1),r=a;
 for(int k=0;k<16;k++){
    auto s=b.g[k]&_mm256_set1_epi16(u->g[k])&a;
    auto t=b.g[15-k]&_mm256_set1_epi16(u->g[15-k])&r;
    a^=s&_mm256_sub_epi16(_mm256_setzero_si256(),s);
    r^=t&_mm256_sub_epi16(_mm256_setzero_si256(),t);
 }
 return _pext_u32(val(a,lo)&val(r,lo),0x55555555);
};
