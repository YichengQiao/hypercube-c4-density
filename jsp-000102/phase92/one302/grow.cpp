#include <cstdio>
#include <cstdint>
#include <array>
#include <cassert>
using namespace std;
using W=uint64_t;
int slot(int x,int j){return 64*j+(x&((1<<j)-1))+((x>>(1+j))<<j);}
int main(){
    array<W,7>a;
    for(int id=0;fread(a.data(),sizeof(W),7,stdin)==7;id++){
      bool live[448];
      for(int i=0;i<448;i++)live[i]=!(a[i/64]>>(i%64)&1);
      for(int x=0;x<128;x++)for(int i=0;i<7;i++)if(!(x>>i&1))
      for(int j=0;j<i;j++)if(!(x>>j&1)){
        int m[]={slot(x,i),slot(x,j),slot(x+(1<<i),j),slot(x+(1<<j),i)};
        int n=0,missing=-1;
        for(int e:m)if(!(a[e/64]>>(e%64)&1)) {missing=e;n++;}
        assert(n>0);
        if(n==1)live[missing]=false;
      }
      for(int e=0;e<448;e++)if(live[e])printf("%d %d\n",id,e);
    }
}
