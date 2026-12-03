#include <cassert>
#include <bit>
#include <algorithm>
#include <iostream>
using namespace std;
int main(int argc,char**argv){
    int sector=stoi(argv[1]);
    int fs[2048][7]={},nr[2048]={},c[1792]={},axis[1792],n=0;
    for(int i=0;i<8;i++)for(int j=0;j<i;j++)for(int x=0;x<256;x++)if(!(x>>i&1)&&!(x>>j&1)){
        for(int e:{8*x+i,8*x+j,8*(x+ (1<<i))+j,8*(x+(1<<j))+i})fs[e][nr[e]++]=n;
        axis[n++]=(1<<i)|(1<<j);
    }
    assert(n==1792);
    long count=0,trans=0;
    int w[15];
    while(cin>>w[0]){
        unsigned parity=0;
        bool s[2048]={};int sz[8][2]={},d[8]={},deg[256]={};
        ++count;
        for(int i=0;i<15;i++){
            if(i)cin>>w[i];
            int e=w[i],x=e/8,t=e%8;
            assert(nr[e]==7&&!s[e]);s[e]=true;
            parity^=1u<<t;
            deg[x]++;deg[x+(1<<t)]++;
            for(int a=0;a<8;a++)if(a!=t)sz[a][(x>>a)&1]++;
            for(int a:fs[e])++c[a];
        }
        bool zero=false;
        for(int e:w)if(all_of(begin(fs[e]),end(fs[e]),[&](int a){return c[a]%2;}))zero=true;
        int defects=0;
        for(int e:w)for(int a:fs[e]){
            if(c[a]&1){
                defects++;
                for(int j=0;j<8;j++)d[j]+=axis[a]>>j&1;
            }
            c[a]=0;
        }
        assert(defects==55&&zero==(sector==2));
        for(int j=0;j<8;j++)assert(d[j]>=5&&d[j]+2*min(sz[j][0],sz[j][1])>=15);
        if(sector==2)continue;
        assert(d[7]==5 && min(sz[7][0],sz[7][1])==7 && (popcount(parity)==1)==(sector==0));
        // Count changes on the actual boundary slots of one-/two-address prisms.
        auto delta=[&](int x,int y){
            int out=0;
            for(int a=0;a<7;a++)if((x^(1<<a))!=y)
                out+=1-2*s[8*(x&~(1<<a))+a];
            return out;
        };
        auto good=[&](int a,int b){
            return a+b<0|| (a+b==0&&min(sz[7][0]+a,sz[7][1]+b)<7);
        };
        bool yes=false;
        for(int x=0;x<128&&!yes;x++)if(deg[x]+deg[x+128]>=4){
            int z=x+128;
            yes=good(delta(x,x),delta(z,z));
            for(int i=0;i<7&&!yes;i++){
                int y=x^(1<<i),r=y+128;
                yes=good(delta(x,y)+delta(y,x),delta(z,r)+delta(r,z));
            }
        }
        trans+=yes;
    }
    cout<<count<<" "<<trans<<"\n";
}
