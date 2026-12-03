// Direct physical audit of every exported near subset in seven coordinates.
#include<cassert>
#include<cstdint>
#include<array>
#include<bit>
#include<fstream>
#include<iostream>
#include<immintrin.h>
using W=uint64_t;
int main(int ac,char**av){
 assert(ac==8);std::ifstream f(av[1],std::ios::binary);
 W lows[6]={},holes;
 int goal[6];for(int k=0;k<6;k++){
   goal[k]=atoi(av[k+2]);for(int x=0;x<64;x++)if(!(x>>k&1))lows[k]|=1ull<<x;
 }
 long n=0,full=0;
 while(f.read((char*)&holes,8)){
    assert(std::popcount(holes)==13);
    W e[2][6];bool tight=true;
    for(int b=0;b<2;b++)for(int d=0;d<6;d++){
       uint32_t u;f.read((char*)&u,4);assert(f);
       W r=e[b][d]=_pdep_u64(u,lows[d]);
       for(int j=0;j<d;j++){
          W t=e[b][j];
          assert(!(r&t&(t>>(1u<<d))&(r>>(1u<<j))));
       }
    }
    for(int d=0;d<6;d++){
       W u=e[0][d],v=e[1][d];
       assert(!(u&v&~holes&(~holes>>(1u<<d))));
       int count=std::popcount(u)+std::popcount(v);
       assert(count<=goal[d] && (count==goal[d]||d>=4));
       if(count!=goal[d])tight=false;
    }
    full+=tight;
    int gap=0;
    for(int i=0;i<4;i++){
       W zone=65535ull<<(16*i);int k=std::popcount(holes&zone);
       assert(k>=2&&k<=4);
       int m=0;for(auto &s:e)for(int d=0;d<4;d++)m+=std::popcount(zone&s[d]);
       int diff=36+2*k-m;
       assert(diff==0||diff==1);gap+=diff;
    }
    assert(gap==goal[5]-38);n++;
 }
 assert(f.gcount()==0);
 std::cout<<n<<" "<<full<<std::endl;
}

