#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <immintrin.h>
using U=uint32_t;
int main(int argc,char**argv){
  int cap[65536];for(int& v:cap)if(scanf("%d",&v)!=1)return 2;
  U mask[10]={};for(int d=0;d<5;d++)for(int x=0;x<32;x++)mask[2*d+(x>>d&1)]|=U(1)<<x;
  int last=argc>1?atoi(argv[1]):7;
  for(int k=1;k<=last;k++){
    // A nonempty set can be translated to contain zero; all objectives are invariant.
    uint64_t c=(uint64_t(1)<<(k-1))-1,n=0;int maxv=0;U best=0;
    do{
       U m=(c<<1)|1;int v=0;
       for(U s:mask)v+=cap[_pext_u32(m,s)];
       if(v>maxv){maxv=v;best=m;}
       n++;if(k==1)break;
       auto u=c&-c,t=c+u;c=t+(((t^c)/u)>>2);
    }while(c<(uint64_t(1)<<31));
    printf("%d %d %u %llu\n",k,maxv,best,(unsigned long long)n);
  }
}

