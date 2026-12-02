// Each switch is a ternary word: its variable axis is *, other bits are fixed.
// Switch permutations, column permutations and independent column complements
// are exactly the Euclidean cube isometries on such unordered switch sets.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Shape=vector<int>;
using Key=array<unsigned short,8>;
using Reps=map<Key,Shape>;
vector<pair<int,int>> edges;
int idx[256][8];
unsigned char metrics[1024][1024];
vector<int> nbr[1024],faces[1024];
int moves[16][1024];
void setup(){
    for(int i=0;i<8;i++)for(int x=0;x<256;x++)if(!(x>>i&1)){
        int id=edges.size();edges.emplace_back(x,i);
        idx[x][i]=idx[x^(1<<i)][i]=id;
    }
    map<array<int,3>,int> fid;
    for(int k=0;k<1024;k++){
        auto [x,i]=edges[k];
        for(int j=0;j<8;j++){
            moves[j][k]=idx[x^(1<<j)][i];
            auto pw=[&](int v){int l=(j+1)%8;return ((v>>j^v>>l)&1)?v^(1<<j)^(1<<l):v;};
            moves[8+j][k]=idx[pw(x)][countr_zero(unsigned(pw(1<<i)))];
            if(i!=j){
                array<int,3> key={min(i,j),max(i,j),x&~(1<<j)};
                if(!fid.count(key))fid[key]=fid.size();
                faces[k].push_back(fid[key]);
            }
        }
        for(int h=0;h<1024;h++){
            auto [y,j]=edges[h];
            int d=popcount(unsigned((x^y)&~((1<<i)|(1<<j))));
            metrics[k][h]=2*d+(i==j);
            if(k!=h && ((i!=j && d==0)||(i==j && d==1)))nbr[k].push_back(h);
        }
        assert(nbr[k].size()==21);
    }
    assert(fid.size()==1792);
}
int canc(const Shape &s){
    static unsigned char freq[1792]={};
    int c=0;
    for(int e:s)for(int f:faces[e])c+=(freq[f]++)%2;
    for(int e:s)for(int f:faces[e])freq[f]=0;
    return c;
}
Key code(const Shape &s){
    int n=s.size();
    vector<pair<vector<int>,int>> rows;
    for(int e:s){
        vector<int> row;for(int f:s)if(e!=f)row.push_back(metrics[e][f]);
        sort(row.begin(),row.end());rows.emplace_back(row,e);
    }
    sort(rows.begin(),rows.end());
    Shape order;vector<pair<int,int>> ties;
    for(int i=0,j;i<n;i=j){
        j=i+1;while(j<n&&rows[i].first==rows[j].first)j++;
        if(j>i+1)ties.emplace_back(i,j);
        for(int a=i;a<j;a++)order.push_back(rows[a].second);
    }
    Key best;best.fill(65535);
    auto recur=[&](auto&& recur,int depth)->void{
        if(depth<int(ties.size())){
            auto [i,j]=ties[depth];
            do{recur(recur,depth+1);}while(next_permutation(order.begin()+i,order.begin()+j));
            return;
        }
        Key key;
        for(int i=0;i<8;i++){
            int ones=0,stars=0;
            for(int j=0;j<n;j++){
                auto [v,a]=edges[order[j]];
                ones|=(v>>i&1)<<j;stars|=(a==i)<<j;
            }
            key[i]=(stars<<n)+min(ones,((1<<n)-1)^stars^ones);
        }
        sort(key.begin(),key.end());best=min(best,key);
    };
    recur(recur,0);return best;
}
vector<Shape> images(Shape a){
    sort(a.begin(),a.end());
    set<Shape> seen{a};vector<Shape> q{a};
    for(size_t p=0;p<q.size();p++)for(auto& pmap:moves){
        Shape t;for(int e:q[p])t.push_back(pmap[e]);sort(t.begin(),t.end());
        if(seen.insert(t).second)q.push_back(t);
    }
    return q;
}
int main(int argc,char** argv){
    assert(argc==2);setup();
    array<Reps,8> con;
    con[1][code({0})]={0};
    for(int k=2;k<=7;k++){
        for(const auto& [_,a]:con[k-1]){
            set<int> grow;
            for(int e:a)grow.insert(nbr[e].begin(),nbr[e].end());
            for(int e:a)grow.erase(e);
            for(int f:grow){
                Shape b=a;b.push_back(f);
                if(k<7||canc(b)==9)con[k].try_emplace(code(b),b);
            }
        }
        cout<<"connected "<<k<<" "<<con[k].size()<<"\n";
    }
    array<Reps,4> groups;groups[0]=con[7];
    // Enumerate component-size partitions and every available cancellation
    // value independently before inspecting any disconnected construction.
    vector<vector<pair<int,int>>> feasible;
    vector<pair<int,int>> state;
    auto parts=[&](auto&& go,int remain,int maxsize,int target)->void{
        if(!remain){if(!target)feasible.push_back(state);return;}
        for(int n=1;n<=min(remain,maxsize);n++){
            set<int> values;for(const auto& [_,s]:con[n])values.insert(canc(s));
            for(int v:values)if(v<=target){
                state.emplace_back(n,v);go(go,remain-n,n,target-v);state.pop_back();
            }
        }
    };
    parts(parts,7,6,9);
    for(const auto& config:feasible){
        assert(config.size()==2);int a=config[0].first,b=config[1].first;
        int group=(a==6?1:a==5?2:3);
        cout<<"partition "<<a<<" "<<config[0].second<<" "<<b<<" "<<config[1].second<<"\n";
        for(const auto& [kb,s2]:con[b])if(canc(s2)==config[1].second){
            auto orb=images(s2);
            for(const auto& [ka,s1]:con[a])if(canc(s1)==config[0].second){
                bool forbid[1024]={};
                for(int e:s1){forbid[e]=true;for(int f:nbr[e])forbid[f]=true;}
                for(const auto& t:orb)if(none_of(t.begin(),t.end(),[&](int e){return forbid[e];})){
                    Shape s=s1;s.insert(s.end(),t.begin(),t.end());
                    assert(canc(s)==9);groups[group].try_emplace(code(s),s);
                }
            }
        }
    }
    array<set<Key>,4> expected;ifstream file(argv[1]);
    while(true){
        int g;if(!(file>>g))break;assert(0<=g&&g<4);Shape s;
        for(int k=0;k<7;k++){
            int x,y;assert(file>>x>>y);assert(0<=x&&x<y&&y<256&&popcount(unsigned(x^y))==1);
            s.push_back(idx[x][countr_zero(unsigned(x^y))]);
        }
        assert(canc(s)==9);assert(expected[g].insert(code(s)).second);
    }
    assert(file.eof());
    for(int g=0;g<4;g++){
        set<Key> got;for(const auto& [k,_]:groups[g])got.insert(k);
        assert(got==expected[g]);cout<<"group "<<g<<" "<<got.size()<<"\n";
    }
}
