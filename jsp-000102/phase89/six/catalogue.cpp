// Signed coordinate columns for the full cube isometry group.
// First quotient columns containing variable coordinates, then the fixed columns by the remaining row stabilizer.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
constexpr int k=5,full=(1<<k)-1;
using EdgeSet=array<int,k>;
array<array<int,1024>,120> actions;
set<vector<int>> seen;
long long distinct=0,connected=0;array<long long,6> core{},total{},kept{};
bool printRows;
int column(int stars,int on){return stars*32+min(on,(full^stars)^on);}
void init(){
    array<int,k> p;iota(p.begin(),p.end(),0);int i=0;
    do{array<int,32> mask{};for(int v=1;v<32;v++)mask[v]=mask[v&(v-1)]|(1<<p[countr_zero(unsigned(v))]);
        for(int s=0;s<32;s++)for(int b=0;b<32;b++)if(!(s&b))actions[i][32*s+b]=column(mask[s],mask[b]);i++;
    }while(next_permutation(p.begin(),p.end()));
}
int dist(int a,int b){
    int x=a/8^b/8;return popcount(unsigned(x&~((1<<(a%8))|(1<<(b%8)))));
}
bool linked(const EdgeSet&es){
    int reach=1;
    for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(reach>>j&1)for(int h=0;h<k;h++){
        int d=dist(es[j],es[h]);
        if(d<=2||(d==3&&es[j]%8==es[h]%8))reach|=1<<h;
    }
    return reach==full;
}
void gray(const vector<int>& special,const vector<int>&stabilizer){
    int m=8-special.size(),ns=special.size();
    array<int,8> ordinary{};
    auto generate=[&](auto&& self,int j,int start)->void{
        if(j<m){for(int x=start;x<16;x++){ordinary[j]=x;self(self,j+1,x);}return;}
        for(int g:stabilizer){
            array<int,8> t{};for(int h=0;h<m;h++)t[h]=actions[g][ordinary[h]];
            sort(t.begin(),t.begin()+m);if(lexicographical_compare(t.begin(),t.begin()+m,ordinary.begin(),ordinary.begin()+m))return;
        }
        array<int,k> axes{},base{};int d=0;
        auto add=[&](int c){
            for(int i=0;i<k;i++){if(c>>(5+i)&1)axes[i]=d;if((c&31)>>i&1)base[i]|=1<<d;}++d;
        };
        for(int c:special)add(c);for(int h=0;h<m;h++)add(ordinary[h]);
        EdgeSet e;for(int i=0;i<k;i++)e[i]=8*base[i]+axes[i];sort(e.begin(),e.end());
        if(adjacent_find(e.begin(),e.end())!=e.end())return;
        ++total[ns];bool keep=linked(e);kept[ns]+=keep;
        if(printRows){cout<<distinct<<' '<<keep;for(int x:e)cout<<' '<<x;cout<<'\n';}
        ++distinct;connected+=keep;
    };
    generate(generate,0,0);
}
void stars(vector<int>&s,int left){
    if(left){int first=left&-left;
        for(int t=left;t;t=(t-1)&left)if(t&first){
            int rest=full^t;
            for(int b=rest;;b=(b-1)&rest){
                if(b<=(rest^b)){s.push_back(column(t,b));stars(s,left^t);s.pop_back();}
                if(!b)break;
            }
        }return;
    }
    vector<int> key=s;sort(key.begin(),key.end());if(seen.contains(key))return;
    vector<int> stabilizer;
    for(int i=0;i<120;i++){vector<int> y;for(int c:key)y.push_back(actions[i][c]);sort(y.begin(),y.end());seen.insert(y);if(y==key)stabilizer.push_back(i);}
    core[s.size()]++;gray(key,stabilizer);
}
int main(int argc,char**argv){
    printRows=argc>1;init();vector<int>s;stars(s,full);
    assert(distinct==1368944);
    cerr<<"total "<<distinct<<" linked "<<connected<<'\n';
    for(int i=1;i<=5;i++)cerr<<i<<' '<<core[i]<<' '<<total[i]<<' '<<kept[i]<<'\n';
}
