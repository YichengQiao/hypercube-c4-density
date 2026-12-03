     if(half<1024){
       for(int i=0;i<half;i++)accum[i]+=f.val[_pext_u32(i,mask)];
     }else{
       // Exactly the same gather. The low four index bits select up to
       // sixteen contiguous entries starting at pext(i,mask), i=0 mod 16.
       int lo=mask&15U;
       unsigned char sh[32];
       for(int j=0;j<16;++j){
           sh[2*j]=2*_pext_u32(j,lo);sh[2*j+1]=sh[2*j]+1;
       }
       __m256i swizzle=_mm256_loadu_si256((const __m256i*)sh);
       for(int i=0;i<half;i+=16){
           auto p=f.val.data()+_pext_u32(i,mask);
           __m256i x;
           if(lo==15)x=_mm256_loadu_si256((const __m256i*)p);
           else if(lo==0)x=_mm256_set1_epi16(*p);
           else{
               __m128i t;
               if(__builtin_popcount(lo)==3)t=_mm_loadu_si128((const __m128i*)p);
               else if(__builtin_popcount(lo)==2)t=_mm_loadl_epi64((const __m128i*)p);
               else t=_mm_loadu_si32(p);
               x=_mm256_shuffle_epi8(_mm256_broadcastsi128_si256(t),swizzle);
           }
           auto q=(__m256i*)(accum.data()+i);
           _mm256_storeu_si256(q,_mm256_add_epi16(_mm256_loadu_si256(q),x));
       }
     }
