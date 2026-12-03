// Enumerate all minimum k-edge repairs in Q7 of one fixed nonzero syndrome weight.
#include "symmetry.hpp"
bool improving(const Shape& s){
    int deg[128]{},hit[1024]{};
    for(int e:s){++deg[e/8];++deg[endv(e)];hit[e]=1;}
    for(int x=0;x<128;x++){
        if(deg[x]>=4)return true;
        for(int i=0;i<7;i++){
            int y=x^(1<<i),k=deg[x]+deg[y]-2*hit[edge(x,i)];
            if(k>=7)return true;
            if(s.size()<9)continue;
            for(int j=i+1;j<7;j++)
                if(k+deg[x^(1<<j)]-2*hit[edge(x,j)]>=9)return true;
        }
    }
    return false;
}
int main(int argc,char**argv){
    assert(argc==3);int t=stoi(argv[1]),d=stoi(argv[2]),C=(6*t-d)/2;
    assert(C>=0&&t<=12&&2*C==6*t-d);geometry();
    vector<int> threshold(t+1);
    threshold[t]=C;
    for(int n=t;n>1;n--)threshold[n-1]=(threshold[n]*(n-2)+n-1)/n;
    Shapes layer{{0}};
    for(int n=1;n<t;n++){
        Shapes next;
        for(const Shape &s:layer){
            int hist[16384]{},current=0,used=0;
            for(int e:s){
                used|=e/8|endv(e);for(int f:squares[e])current+=hist[f]++%2;
            }
            int h=bit_width(unsigned(used));
            for(int e:all_edges){
                if(e/8>=128||e%8>=7||binary_search(s.begin(),s.end(),e))continue;
                int extra=e/8>>h;
                if((extra&(extra+1))||(e%8>=h&&e%8!=h+popcount(unsigned(extra))))continue;
                int value=current;for(int f:squares[e])value+=hist[f]&1;
                if(value<threshold[n+1]||value>C)continue;
                Shape ext=s;ext.push_back(e);
                if(!improving(ext))next.insert(canonical(ext));
            }
        }
        swap(layer,next);
    }
    for(const auto&s:layer){for(int e:s)cout<<e<<' ';cout<<'\n';}
}

