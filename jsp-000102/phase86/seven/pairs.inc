if(half>delta && half>=32){
      // Fused signed-byte maximum and saturated differences.
      auto pair=[&](auto a,auto b,auto c){
          auto x=_mm256_loadu_si256((const __m256i*)a);
          auto y=_mm256_loadu_si256((const __m256i*)b);
          auto m=_mm256_max_epi8(x,y);
          _mm256_storeu_si256((__m256i*)a,_mm256_subs_epi8(m,x));
          _mm256_storeu_si256((__m256i*)b,_mm256_subs_epi8(m,y));
          _mm256_storeu_si256((__m256i*)c,m);
      };
      if(delta>=32){
          for(int i=0;i<half;i+=2*delta) for(int z=0;z<delta;z+=32)
              pair(accum.data()+i+z,accum.data()+i+z+delta,result.val.data()+i/2+z);
      } else {
          unsigned char q[32],r[32];
          for(int j=0;j<32;j++){
              q[j]=j^delta;
              int k=j%8;
              r[j]=(k/delta)*2*delta + k%delta;
          }
          auto flip=_mm256_loadu_si256((const __m256i*)q),keep=_mm256_loadu_si256((const __m256i*)r);
          for(int i=0;i<half;i+=32){
              auto a=(__m256i*)(accum.data()+i);
              auto x=_mm256_loadu_si256(a);
              auto y=delta==16?_mm256_permute2x128_si256(x,x,1):_mm256_shuffle_epi8(x,flip);
              auto m=_mm256_max_epi8(x,y);
              _mm256_storeu_si256(a,_mm256_subs_epi8(m,x));
              auto z=delta==16?m:_mm256_permute4x64_epi64(_mm256_shuffle_epi8(m,keep),0xd8);
              _mm_storeu_si128((__m128i*)(result.val.data()+i/2),_mm256_castsi256_si128(z));
          }
      }
   } else
