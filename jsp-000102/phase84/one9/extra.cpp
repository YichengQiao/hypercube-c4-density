// Choose an edge with sufficiently high initial loss. Interactions
// of remaining edges can add at most one cancellation per pair.
int count=15-i;
if(2*due<count)return;
int minloss=max(0,(due-count*(count-1)/2+count-1)/count);
for(int j=0;j<448;j+=32){
    auto a=_mm256_loadu_si256((__m256i*)(loss+j));
    unsigned u=~(unsigned)_mm256_movemask_epi8(_mm256_cmpgt_epi8(_mm256_set1_epi8(minloss),a));
    for(;u;u&=u-1){
        int index=j+countr_zero(u),e=pool[index];
        if(inside[e])continue;
        inside[e]=true;
        go(e,0);
        inside[e]=false;
    }
}
