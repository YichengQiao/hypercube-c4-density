#include "ternary.hpp"
// Enumerate every small connected shore, independent of the primary star counts.
bool closer(const Shape& es,bool full){
    array<int,128> degree{};set<pair<int,int>> support;
    for(int e:es){auto[u,i]=edges[e];int v=u^(1<<i);++degree[u];++degree[v];support.insert({u,v});}
    if(*max_element(degree.begin(),degree.end())>=4)return true;
    if(!full)return false;
    for(int x=0;x<128;x++)for(int i=0;i<7;i++){
        int y=x^(1<<i),a=degree[x]+degree[y]-2*support.contains(minmax(x,y));
        if(2*a>12)return true;
        for(int j=0;j<i;j++){
            int z=x^(1<<j),b=a+degree[z]-2*support.contains(minmax(x,z));
            if(2*b>17)return true;
        }
    }
    return false;
}
int main(int argc,char**argv){
    assert(argc==3);int t=stoi(argv[1]),C=(6*t-stoi(argv[2]))/2;setup();
    vector<int> q(t+1);q[t]=C;for(int n=t;n>1;n--)q[n-1]=(q[n]*(n-2)+n-1)/n;
    Reps layer{{code({0}),{0}}};vector<int> choices;
    for(size_t e=0;e<edges.size();e++)if(edges[e].first<128&&edges[e].second<7)choices.push_back(e);
    for(int n=2;n<=t;n++){
        Reps next;
        for(auto&[key,base]:layer){
            unsigned char hits[1792]{};int c=0;for(int e:base)for(int f:faces[e])c+=hits[f]++%2;
            for(int e:choices){
                if(find(base.begin(),base.end(),e)!=base.end())continue;
                int val=c;for(int f:faces[e])val+=hits[f]%2;
                if(val<q[n]||val>C)continue;
                Shape s=base;s.push_back(e);if(closer(s,n==t))continue;
                next.try_emplace(code(s),s);
            }
        }
        layer=move(next);
    }
    set<Key> wanted;int e;
    while(cin>>e){Shape s{idx[e/8][e%8]};for(int i=1;i<t;i++){cin>>e;s.push_back(idx[e/8][e%8]);}
        assert(wanted.insert(code(s)).second);
    }
    assert(wanted.size()==layer.size());for(auto&[key,s]:layer)assert(wanted.contains(key));
    cout<<wanted.size()<<'\n';
}

