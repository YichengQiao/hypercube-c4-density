// Independently intersect three graphs using augmenting paths and forbidden-site branch.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
using U=uint64_t;
struct Problem {
 U nb[3][64]{},holes{},solution[3]{}; long long nodes=0;
 U optimum(int k,U ban){
    int mate[64];std::fill(mate,mate+64,-1);U left=0;
    for(int x=0;x<64;++x)if(!(std::popcount(unsigned(x))&1)&&!(ban>>x&1))left|=U(1)<<x;
    auto aug=[&](auto&& self,int x,U& visited)->bool {
        U choice=nb[k][x]&~(ban|visited);
        while(choice){
            int y=std::countr_zero(choice);visited|=U(1)<<y;
            if(mate[y]<0 || self(self,mate[y],visited)){mate[y]=x;return true;}
            choice&=~visited;
        }
        return false;
    };
    U free=left;for(U a=left;a;a&=a-1){int x=std::countr_zero(a);U seen=0;if(aug(aug,x,seen))free^=U(1)<<x;}
    U R=free,S=0,front=free;
    while(front){
        U reached=0;for(U a=front;a;a&=a-1)reached|=nb[k][std::countr_zero(a)];
        reached&=~(ban|S);S|=reached;front=0;
        for(U a=reached;a;a&=a-1){int y=std::countr_zero(a);assert(mate[y]>=0);front|=U(1)<<mate[y];}
        front&=~R;R|=front;
    }
    return (R | ~(left|S))&~ban;
 }
 bool find(U a,U b,U c){
    nodes++;U x=optimum(0,a),y=optimum(1,b);
    if(std::popcount(x)+std::popcount(y)<85)return false;
    U z=optimum(2,c);if(std::popcount(z)<36)return false;
    U conflict=x&y&z&~holes;
    if(!conflict){solution[0]=x;solution[1]=y;solution[2]=z;return true;}
    U pick=conflict&-conflict;
    return find(a|pick,b,c)||find(a,b|pick,c)||find(a,b,c|pick);
 }
};
int main() {
 long long id;while(std::scanf("%lld",&id)==1) {
    Problem p{};unsigned long long h;std::scanf("%llu",&h);p.holes=h;
    U col[4][6];for(auto& row:col)for(auto& z:row){unsigned long long a;std::scanf("%llu",&a);z=a;}
    for(int d=0;d<6;d++) {
        U edge[3]={col[0][d]&col[2][d],col[1][d]&col[3][d],col[2][d]&col[3][d]};
        for(int k=0;k<3;k++)for(U a=edge[k];a;a&=a-1){
            int x=std::countr_zero(a),y=x^(1<<d);p.nb[k][x]|=U(1)<<y;p.nb[k][y]|=U(1)<<x;
        }
    }
    bool sat=p.find(0,0,0);std::printf("%lld %d %lld %llu %llu %llu\n",id,sat,p.nodes,(unsigned long long)p.solution[0],(unsigned long long)p.solution[1],(unsigned long long)p.solution[2]);
 }
}

