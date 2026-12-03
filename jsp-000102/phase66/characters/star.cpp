#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>
using namespace std;
using I=long long;
struct Price {vector<int> costs; int budget;};
int nC(int n,int k) {
    if(n<k)return 0;
    int z=1;for(int i=1;i<=k;++i)z=z*(n-i+1)/i;
    return z;
}
// Marginal increments in the cheapest two star degrees sharing a cap.
static int maximum(const vector<int>& caps,const Price& q) {
    array<int,8> num{};
    int budget=q.budget-2*int(caps.size())*q.costs.front();
    for(auto c:caps)for(int t=0;t<c;++t)++num[t/2];
    int sum=0;
    for(int k=0;k+1<int(q.costs.size());++k) {
        int marginal=q.costs[k+1]-q.costs[k];
        if(k && marginal<q.costs[k]-q.costs[k-1])abort();
        int take=marginal?min(num[k],budget/marginal):num[k];
        sum+=take;budget-=take*marginal;
        if(take<num[k])break;
    }
    return sum;
}
vector<Price> prices(int d) {
    vector<Price> out;
    for(int k=2;k<=3;++k) {
        vector<int> c;
        for(int t=0;t<=d;++t)c.push_back(nC(t,k));
        // For k=2,3 at most one same-parity vertex is full in each k-cube.
        out.push_back({c,2*nC(d,k)*(1<<(d-k))});
    }
    if(d>=6) {
        int f[]={-5,-5,-5,4,16,40,82};
        vector<int> c;
        for(int t=0;t<=d;++t) {
            int sum=0;
            for(int j=0;j<=6;++j)sum+=nC(t,j)*nC(d-t,6-j)*f[j];
            c.push_back(sum);
        }
        out.push_back({c,2*632*nC(d,6)*(1<<(d-6))});
    }
    return out;
}
int main(){
    array<vector<Price>,8> cost;
    for(int d=3;d<=7;++d)cost[d]=prices(d);
    array<array<int,2>,128> charside{};
    int group;unsigned word;
    while(cin>>group>>word) {
        array<int,128> holes;for(auto& h:holes)cin>>h;
        for(int m=1;m<128;++m) {
            charside[m]={0,0};
            for(int x=0;x<128;++x)charside[m][popcount(unsigned(x&m))%2]+=holes[x];
        }
        int name=0,worst=10000;
        for(int axes=1;axes<128;++axes) {
            const int dim=popcount(unsigned(axes));
            if(dim<3)continue;
            int upper=0;
            for(int base=0;base<128;++base) if(!(base&axes)) {
                array<vector<int>,2> caps;
                for(int sub=axes;;sub=(sub-1)&axes) {
                    int x=base|sub,available=dim;
                    if(holes[x]) available=2*dim;
                    else for(auto a=axes;a;a&=a-1)available+=holes[x^(a&-a)];
                    caps[popcount(unsigned(sub))%2].push_back(available);
                    if(!sub)break;
                }
                int cell=10000;
                for(auto& shore:caps)for(auto& p:cost[dim])cell=min(cell,maximum(shore,p));
                upper+=cell;
            }
            if(upper-85*dim<worst){worst=upper-85*dim;name=axes;}
        }
        int gap=50,normal=0;
        for(int a=1;a<128;++a) {
            int w=popcount(unsigned(a)),target=w<=2?9:w<=5?5:w==6?1:3;
            int h=min(charside[a][0],charside[a][1])-target;
            if(h<gap){gap=h;normal=a;}
        }
        cout<<group<<' '<<word<<' '<<worst<<' '<<name<<' '<<gap<<' '<<normal<<'\n';
    }
}
