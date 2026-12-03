// Order of the Q6 affine-coordinate stabilizer of the twelve holes.
#define FAR_HELPERS_ONLY
#include "far.cpp"
int main(){
 U H;int high,nph;long ways;
 while(cin>>H>>high>>nph>>ways){
  if(high!=54||ways>8192)continue;int size=0;U key=~U(0);Tiny p{0,1,2,3,4,5};
  do{
   int v[64]={};for(int x=1;x<64;x++)v[x]=v[x&(x-1)]|(1<<p[countr_zero((unsigned)x)]);
   U tr[64]={};for(U b=H;b;b&=b-1)tr[0]|=1ULL<<v[countr_zero(b)];
   for(int t=0;t<64;t++){if(t)tr[t]=movebit(tr[t&(t-1)],countr_zero((unsigned)t));size+=tr[t]==H;key=min(key,tr[t]);}
  }while(next_permutation(p.begin(),p.end()));
  cout<<H<<" "<<key<<" "<<size<<" "<<ways<<"\n";
 }
}
