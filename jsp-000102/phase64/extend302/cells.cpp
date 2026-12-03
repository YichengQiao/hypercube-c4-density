#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;using W=uint32_t;
int edge(int x,int d){int y=popcount((unsigned)x)%2?x^(1<<d):x;return 8*d+(y&7);}
int mv(int v,int d){if(d==3)return v;const int m[]={85,51,15};int t=1<<d;return ((v&m[d])<<t)|((v>>t)&m[d]);}
vector<W> squares,large;map<W,W> canon;
void maximal(W deleted,W kept){
    W priv=0,next=0;int m=5;
    for(W s:squares){W lost=s&deleted;if(lost==0){W opt=s&~kept;int k=popcount(opt);if(!k)return;if(k<m){m=k;next=opt;}}
        else if(has_single_bit(lost))priv|=lost;}
    if((priv&deleted)!=deleted)return;
    if(!next){large.push_back(~deleted);return;}
    while(next){W e=next&-next;next^=e;maximal(deleted|e,kept);kept|=e;}
}
int match(W K,int threshold){
    if(threshold<=0)return 0;
    int used=0,open=255,free=255,m[4]={},g[4];
    for(int d=0;d<4;d++){g[d]=(K>>(8*d))&255;m[d]=g[d]&open&mv(free,d);open^=m[d];free^=mv(m[d],d);}
    used=8-popcount((unsigned)open);
    while(used<threshold){
        int front=open,seen=0,prev[4]={},last=0;
        while(front&&!last){int reach=0;for(int d=0;d<4;d++){int z=mv(front&g[d],d)&~seen;seen|=z;reach|=z;prev[d]|=z;}
            last=reach&free;front=0;if(!last)for(int d=0;d<4;d++)front|=mv(reach,d)&m[d];}
        if(!last)break;last&=-last;free^=last;
        while(true){int d=0;while(!(prev[d]&last))d++;int x=mv(last,d),p=0;while(p<4&&!(m[p]&x))p++;
            m[d]|=x;if(p==4){open^=x;break;}m[p]^=x;last=mv(x,p);}
        ++used;
    }return used;
}
int main(){
    for(int d=0;d<4;d++)for(int j=0;j<d;j++)for(int x=0;x<16;x++)if(!(x&(1<<d|1<<j)))
        squares.push_back((1u<<edge(x,d))|(1u<<edge(x^(1<<j),d))|(1u<<edge(x,j))|(1u<<edge(x^(1<<d),j)));
    maximal(0,0);sort(large.begin(),large.end());if(adjacent_find(large.begin(),large.end())!=large.end()||large.size()!=140088)abort();
    sort(large.begin(),large.end(),[](W x,W y){return popcount(x)>popcount(y);});
    int n;cin>>n;map<W,int> price;
    for(int i=0;i<n;i++){
        W w;cin>>w;if(!canon.count(w)){
            array<int,4> p{0,1,2,3};vector<W> orbit;do {int trans[16]={};for(int x=1;x<16;x++)trans[x]=trans[x&(x-1)]|(1<<p[countr_zero((unsigned)x)]);
                for(int z=0;z<16;z++){W v=0;for(W bits=w;bits;bits&=bits-1){int e=countr_zero(bits),d=e/8,x=e%8;
                    x|=(popcount((unsigned)x)&1)<<3;v|=1u<<edge(trans[x]^z,p[d]);}orbit.push_back(v);}
            }while(next_permutation(p.begin(),p.end()));W key=*min_element(orbit.begin(),orbit.end());for(W v:orbit)canon[v]=key;
        }
        W key=canon[w];if(!price.count(key)){
            int best=0;for(auto v:large){int k=16+popcount(v)-best;if(k<=0)break;int m=match(v&key,k);best=max(best,16+popcount(v)-m);}
            price[key]=best;
        }
        cout<<w<<' '<<key<<' '<<price[key]<<'\n';
    }cerr<<large.size()<<' '<<price.size()<<'\n';return 0;
}
