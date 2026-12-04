#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
int edge(int x,int k){return 8*(x&~(1<<k))+k;}
int endv(int e){return e/8^(1<<(e%8));}
using Face=array<int,4>;
Face square(int e,int k){int x=e/8,a=e%8;return {e,edge(x^(1<<k),a),edge(x,k),edge(endv(e),k)};}

struct Frame{
 int left,right;array<int,4> plus{};bool old[2048]{},add[2048]{};int forced_degree[256]{};
 uint32_t reached[2048]{};bool suitable[4096]{};vector<int> pool;vector<array<int,8>> group;
 long long total[2]{},paid[2]{},classes[2]{};array<int,6> m{};
 Frame(int l,int r):left(l),right(r){
   old[0]=true;m[0]=0;
   for(int b=1;b<=4;++b){int a=b<=l?edge(0,b):b<=l+r?edge(1,b):edge(1<<b,0);plus[b-1]=a;add[a]=true;
     for(int e:square(0,b))if(e!=a)old[e]=true;}
   for(int e=0;e<2048;e++)if(old[e]){forced_degree[e/8]++;forced_degree[endv(e)]++;}
   for(int j=0;j<4;j++){
     int i=0;for(int b=0;b<8;b++)if(b!=plus[j]%8){auto f=square(plus[j],b);bool viable=true;
       for(int e:f)if(e!=plus[j]&&add[e])viable=false;
       if(viable)for(int e:f)if(e!=plus[j])reached[e]|=1u<<(7*j+i);++i;}
   }
   for(int e=1;e<2048;e++)if(reached[e]&&!add[e])pool.push_back(e);
 }
};
