// Canonicalize an actual Q7 with its unique direction 6 of weight 52.
#define FAR_HELPERS_ONLY
#include "far.cpp"
int main(int argc,char** argv){
 assert(argc==3);ifstream src(argv[1]);ofstream out(argv[2]);int id;U H;
 while(src>>id>>H){
  array<unsigned char,128> w;for(auto& x:w){int t;src>>t;x=t;}
  U lowest=~U(0);array<unsigned char,128> best;best.fill(255);
  Tiny p{0,1,2,3,4,5};do{
   array<int,64> v{};for(int x=1;x<64;x++)v[x]=v[x&(x-1)]|(1<<p[countr_zero(unsigned(x))]);
   U original=0;for(U u=H;u;u&=u-1)original|=1ULL<<v[countr_zero(u)];
   U moved[64];moved[0]=original;
   for(int t=1;t<64;t++)moved[t]=movebit(moved[t&(t-1)],countr_zero((unsigned)t));
   for(int t=0;t<64;t++)if(moved[t]<=lowest){
    if(moved[t]<lowest){lowest=moved[t];best.fill(255);}
    for(int h=0;h<2;h++){
      array<unsigned char,128> g;
      for(int x=0;x<128;x++)g[(v[x&63]^t)^((x&64)^(64*h))]=v[w[x]&63]|(w[x]&64);
      best=min(best,g);
    }
   }
  }while(next_permutation(p.begin(),p.end()));
  out<<id<<" "<<lowest<<" ";
  static char hex[]="0123456789abcdef";for(int x:best)out<<hex[x>>4]<<hex[x&15];out<<"\n";
 }
}
