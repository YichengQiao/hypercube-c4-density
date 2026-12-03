#include <bit>
#include <cassert>
#include <string>
#include <sstream>
#include <iostream>
#include <cstdint>
using namespace std;
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);string line;int total=0,prom[4]{};
    while(getline(cin,line)){
        total++;
        istringstream in(line);uint64_t h,g[7];in>>h;g[6]=~h;
        for(int i=0;i<6;i++)in>>g[i];
        for(int i=0;i<6;i++){uint64_t z;in>>z;g[i]|=z<<32;}
        int e=0;
        for(int i=0;i<6;i++){int q;in>>q;assert(in&&q==popcount(g[i]));e+=q;}
        assert(e==247&&popcount(g[6])==51&&popcount(g[5])==37);
        auto on=[&](int x,int i){
            int p=(1<<i)-1;return (g[i]>>((x&p)|((x>>1)&~p)))&1;
        };
        int type=0;
        for(int i=0;i<7;i++)for(int x=0;x<128;x++)if(!(x&(1<<i))){
            bool blocked=false;
            for(int j=0;j<7;j++)if(i!=j&&on(x,j)&&on(x^(1<<i),j)&&on(x^(1<<j),i)){
                blocked=true;break;
            }
            if(blocked)assert(!on(x,i));
            else if(!on(x,i)&&i!=5)type|= (i==6?2:1);
        }
        prom[type]++;
        if(!type)cout<<line<<"\n";
    }
    cerr<<total;for(int a:prom)cerr<<" "<<a;cerr<<"\n";
}
