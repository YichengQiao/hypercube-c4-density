  // Translation by a fixed vertex is an involution. Move the far
  // chamber in the greedy filter, and realize the inverse near image
  // only after the filter passes.
  __m256i vec[4][2][16];
  for(int i=0;i<4;i++){
    Graph images[32];shift(far[i],images);
    for(int p=0;p<2;p++)for(int x=0;x<16;x++){
       uint16_t tmp[16];for(int y=0;y<16;y++)tmp[y]=images[16*p+y][x];
       vec[i][p][x]=_mm256_loadu_si256((__m256i*)tmp);
    }
  }
  auto allow=[](__m256i u,int n){
    const auto tab=_mm256_broadcastsi128_si256(_mm_setr_epi8(0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4));
    const auto f=_mm256_set1_epi8(15);
    u=_mm256_add_epi8(_mm256_shuffle_epi8(tab,u&f),_mm256_shuffle_epi8(tab,_mm256_srli_epi16(u,4)&f));
    u=_mm256_maddubs_epi16(u,_mm256_set1_epi8(1));
    return _mm256_movemask_epi8(_mm256_cmpgt_epi16(u,_mm256_set1_epi16(15-n)));
  };
  for(auto N:small){
    for(auto [k,j]:perm[spec(N)]){
      Graph ground=graph(ops[k].apply(N)),images[32];
      bool ready=false;
      for(int i=0;i<4;i++){
         int quota=cap[i][j];if(!quota)continue;
         U bits=0;
         for(int p=0;p<2;p++){
            auto g=vec[i][p];
            __m256i u=_mm256_set1_epi16(-1),v=u;
            for(int y=0;y<16;y++){
               auto t=g[y]&_mm256_set1_epi16(ground[y])&u;
               auto t1=g[15-y]&_mm256_set1_epi16(ground[15-y])&v;
               u^=t&_mm256_sub_epi16(_mm256_setzero_si256(),t);
               v^=t1&_mm256_sub_epi16(_mm256_setzero_si256(),t1);
            }
            bits|=_pext_u32(allow(u,quota)&allow(v,quota),0x55555555)<<(16*p);
         }
         if(bits&&!ready){shift(ground,images);ready=true;}
         for(;bits;bits&=bits-1){
             int a=countr_zero(bits);
             Graph x=images[a];
             if(gap==0)assert(x==graph(ops[k+xx(a)].apply(N)));
             gr[0]=x;
             if(greedy(x,far[i],0)<32-cap[i][j])continue;
