#include <array>
#include <iostream>
#include <set>
#include <bit>
using namespace std;
int main(){
    unsigned r[6],m[6][6]{};
    for(int j=0;j<6;j++)for(int d=0;d<6;d++)if(j!=d)
        for(int x=0;x<32;x++)if(x>>(j-(j>d))&1)m[j][d]|=1u<<x;
    set<array<int,8>> seen;
    while(cin>>r[0]>>r[1]>>r[2]>>r[3]>>r[4]>>r[5]){
        for(int a=0;a<6;a++)for(int b=0;b<6;b++)if(a!=b){
            array<int,8> v{};
            for(int j=0;j<6;j++)if(j!=a&&j!=b)
                for(int k=0;k<4;k++)v[k]+=popcount(r[j]&(k&1?m[a][j]:~m[a][j])&(k&2?m[b][j]:~m[b][j]));
            for(int k=0;k<2;k++){
                v[4+k]=popcount(r[a]&(k?m[b][a]:~m[b][a]));
                v[6+k]=popcount(r[b]&(k?m[a][b]:~m[a][b]));
            }
            for(int k=0;k<4;k++){
                array<int,8> q;
                for(int x=0;x<4;x++)q[x]=v[x^k];
                for(int x=4;x<6;x++)q[x]=v[x^(k>>1)];
                for(int x=6;x<8;x++)q[x]=v[x^(k&1)];
                seen.insert(q);
            }
        }
    }
    for(auto r:seen){for(auto e:r)cout<<e<<" ";cout<<"\n";}
}

