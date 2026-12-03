uint32_t V[5][65536];
bool test(G const &a,G const &b,int limit=7){
 int highest=0;
 unsigned found[5];
 for(int k=0;k<5;k++){
    unsigned f=a[k]&b[k];
    found[k]=f;
    int h=N(f);
    if(h>limit)return false;
    if(h>N(found[highest]))highest=k;
 }
 if(found[highest]==0)return true;
 uint32_t taken=V[highest][found[highest]];
 for(int k=0;k<5;k++){
   if(!found[k]||k==highest)continue;
   uint32_t u=V[k][found[k]]&~taken;
   // retain only free endpoint pairs
   uint32_t s=u&(u>>(1<<k))&V[k][0];
   taken|=s|(s<<(1<<k));
   if(N(taken)>2*limit)return false;
 }
 return matching(a,b,~0u)<=limit;
}
void boot(){
 for(int k=0;k<5;k++){
   for(int i=1;i<65536;i++){
      int z=add(__builtin_ctz(i),k);
      V[k][i]=V[k][i&(i-1)]|(1u<<z)|(1u<<(z+(1<<k)));
   }
   for(int x=0;x<16;x++)V[k][0]|=1u<<add(x,k);
 }
}
