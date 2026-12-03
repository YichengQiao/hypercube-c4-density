struct Branch{
 H6 base,mandatory;
 int shift,lim;M *ab,*can;S need;
 int nodes=0;
 bool go(){
   if(++nodes>128)return true;
   S loss;
   for(int i=0;i<5;i++)loss[i]=N(can[i])-need[i];
   int a=-1,b=-1;M x=0;int best=4;
   for(int i=0;i<5;i++)for(int j=0;j<i;j++){
     M t=can[i]&can[j]&(can[i]>>(1<<j))&(can[j]>>(1<<i));if(!t)continue;
     if(!loss[i]&&!loss[j])return false;
     int q=bool(loss[i])+bool(loss[j]);
     if(q<best){best=q;x=t&-t;a=i;b=j;}
   }
   if(a<0){
    H6 share={};H6 g=base;
    int r=accumulate(loss.begin(),loss.end(),0);
    for(int i=0;i<5;i++){share[i]=can[i]&ab[i];g[i]|=Q(can[i])<<shift;}
    if(greedy(share)>lim+r||augment(share)>lim+r)return false;
    if(greedy(multi(g,mandatory))>24+r||augment(multi(g,mandatory))>24+r)return false;
    if(!r)return true;
    for(int i=0;i<5;i++)if(loss[i]){
      for(M t=can[i];t;t&=t-1){
        M m=t&-t;can[i]^=m;bool ans=go();can[i]^=m;if(ans)return true;
      }
      return false;
    }
   }
   for(int i:{a,b})if(loss[i]){
     for(M m:{x,M(x<<(1<<(a+b-i)))}){
       can[i]^=m;bool ans=go();can[i]^=m;if(ans)return true;
     }
   }
   return false;
 }
};
