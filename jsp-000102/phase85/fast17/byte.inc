if(half<32){
       for(int i=0;i<half;i++)accum[i]=max(-128,accum[i]+f.val[_pext_u32(i,mask)]);
     }else{
       unsigned lo=mask&31;
       unsigned char perm[32];
       for(int j=0;j<32;j++)perm[j]=_pext_u32(j,lo);
       __m256i idx=_mm256_loadu_si256((const __m256i*)perm);
       for(int i=0;i<half;i+=32){
           const signed char *p=f.val.data()+_pext_u32(i,mask);
           __m256i x;
           if(lo==31)x=_mm256_loadu_si256((const __m256i*)p);
           else if(lo==0)x=_mm256_set1_epi8(*p);
           else{
               __m128i t;
               if(popcount(lo)==4)t=_mm_loadu_si128((const __m128i*)p);
               else if(popcount(lo)==3)t=_mm_loadl_epi64((const __m128i*)p);
               else if(popcount(lo)==2)t=_mm_loadu_si32(p);
               else t=_mm_loadu_si16(p);
               x=_mm256_shuffle_epi8(_mm256_broadcastsi128_si256(t),idx);
           }
           auto q=(__m256i*)(accum.data()+i);
           _mm256_storeu_si256(q,_mm256_adds_epi8(_mm256_loadu_si256(q),x));
       }
     }
