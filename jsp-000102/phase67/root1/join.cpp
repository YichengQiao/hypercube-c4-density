#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
using namespace std;
int indir[256],cap[4096],usable[4096],ss[6];
int slot(int x,int d){return d*4+(x&((1<<d)-1))+((x>>(d+1))<<d);}
int spread(int x,int d){return (x&((1<<d)-1))+((x>>d)<<(d+1));}
int packhalf(uint32_t w,int t){int q=0;for(int a=0;a<3;a++)q|=((w>>(8*a+4*t))&15)<<(4*a);return q;}
void init(){
    int k=0;
    for(int a=0;a<3;a++)for(int b=0;b<a;b++)for(int x=0;x<8;x++)if(!(x&((1<<a)|(1<<b))))
        ss[k++]=(1<<slot(x,a))|(1<<slot(x^(1<<b),a))|(1<<slot(x,b))|(1<<slot(x^(1<<a),b));
    assert(k==6);
    for(int m=0;m<4096;m++){
        bool ok=true;for(auto q:ss)if((q&m)==q)ok=false;
        usable[m]=ok;cap[m]=ok?popcount(unsigned(m)):0;
        for(int j=0;j<12;j++)if(m>>j&1)cap[m]=max(cap[m],cap[m^(1<<j)]);
    }
    for(int j=0;j<256;j++)for(int d=0;d<3;d++)for(int t=0;t<4;t++){
        int x=spread(t,d);if((j>>x&1)&&(j>>(x^(1<<d))&1))indir[j]|=1<<(4*d+t);
    }
}
int main(){init();unsigned w;int h,c;
 while(scanf("%u%d%d",&w,&h,&c)==3){
    int forb=indir[255^h],nearh=(w>>24)&(255^h);int near[2]={packhalf(w,0),packhalf(w,1)};
    unordered_map<int,int> memo;array<unsigned char,65536> scores;int peak=0;
    for(int hi=0;hi<256;hi++)for(int lo=0;lo<256;lo++){
        int key=hi*256+lo;scores[key]=0;if(hi&lo&nearh)continue;
        int a=4095^(near[0]&indir[lo]),b=4095^(near[1]&indir[hi]);
        if(popcount(unsigned(a))>popcount(unsigned(b))||(popcount(unsigned(a))==popcount(unsigned(b))&&a>b))swap(a,b);
        int pair=a*4096+b,best=0;auto it=memo.find(pair);
        if(it!=memo.end())best=it->second;
        else{
          int ub=cap[a]+cap[b];
          if(!(a&b&forb))best=ub;
          else for(int t=a;;t=(t-1)&a){
              if(usable[t])best=max(best,popcount(unsigned(t))+cap[b&~(t&forb)]);
              if(best==ub||!t)break;
          }
          memo.emplace(pair,best);
        }
        int p=best+popcount(unsigned(key));scores[key]=p;peak=max(peak,p);
    }
    assert(peak==c);fwrite(scores.data(),1,scores.size(),stdout);
 }
}
