// Enumerate insertions into the 42 previously empty slots. Branch on mandatory hits by demoted doubles.
#include "../../phase64/layers/matching.hpp"
#include <string>
#include <cstdlib>
using V=array<int,7>;
int role[448];Bank intersection,deleted,forbidden;V used{},quota{},base{};
vector<int> zeros,choice,ds;vector<vector<vector<int>>> blockers(448);
vector<vector<int>> constraints;
long long supports=0,valid_quota=0,nodes=0,front=0;
int radius,heavy;bool emit,no_match,original_axis;
bool in(const Bank& a,int e){return a[e>>6]&(U(1)<<(e&63));}
void toggle(Bank& a,int e){a[e>>6]^=U(1)<<(e&63);}
void search(){
    ++nodes;vector<int> best;bool required=false;
    for(const auto& c:constraints){
        bool hit=false;vector<int> options;
        for(int e:c){
            if(in(deleted,e)){hit=true;break;}
            if(used[e>>6]<quota[e>>6]&&!in(forbidden,e))options.push_back(e);
        }
        if(hit)continue;if(options.empty())return;
        if(!required||options.size()<best.size()){required=true;best=options;}
    }
    if(!required){
        Bank current,m;
        for(int j=0;j<7;j++)current[j]=intersection[j]&~deleted[j];
        if(!no_match && matching(current,current,44,&m)>=44){
            required=true;
            for(int j=0;j<7;j++)if(used[j]<quota[j]){
                U v=m[j]&~forbidden[j];while(v){best.push_back(64*j+countr_zero(v));v&=v-1;}
            }
        }else{
            int d=0;while(d<7&&used[d]==quota[d])d++;
            if(d==7){
                ++front;if(emit){cout<<"W "<<radius<<' '<<heavy;for(int e:choice)cout<<' '<<e;cout<<" /";for(int e:ds)cout<<' '<<e;cout<<'\n';}
                return;
            }
            U v=intersection[d]&~(forbidden[d]|deleted[d]);
            while(v){best.push_back(64*d+countr_zero(v));v&=v-1;}
        }
    }
    for(int e:best){
        int d=e>>6;ds.push_back(e);++used[d];toggle(deleted,e);
        search();
        toggle(deleted,e);--used[d];ds.pop_back();toggle(forbidden,e);
    }
    for(int e:best)toggle(forbidden,e);
}
void insertions(int at,int remaining){
    if(remaining){
        for(int j=at;j+remaining<=(int)zeros.size();j++){choice.push_back(zeros[j]);insertions(j+1,remaining-1);choice.pop_back();}
        return;
    }
    ++supports;quota=base;for(int e:choice)++quota[e>>6];
    for(int k:quota)if(k<0)return;
    ++valid_quota;constraints.clear();
    for(int e:choice)for(auto& triple:blockers[e])constraints.push_back(triple);
    search();
}
int main(int argc,char**argv){
    int highest=atoi(argv[1]);
    for(int j=2;j<argc;j++){
        string arg=argv[j];
        if(arg=="--emit") emit=true;
        else if(arg=="--no-match")no_match=true;
        else if(arg=="--original")original_axis=true;
        else return 2;
    }
    V initial{};
    for(int e=0;e<448;e++){cin>>role[e];int d=e>>6;initial[d]+=role[e];
        if(role[e]==2)toggle(intersection,e);if(!role[e])zeros.push_back(e);}
    int squares;cin>>squares;while(squares--){array<int,4> q;int z=-1;vector<int>b;
        for(int& e:q){cin>>e;if(role[e]==0)z=e;if(role[e]==2)b.push_back(e);}
        if(z>=0&&b.size()==3)blockers[z].push_back(b);
    }
    for(radius=0;radius<=highest;radius++)for(heavy=0;heavy<7;heavy++){
        if(original_axis && heavy!=1)continue;
        for(int k=0;k<7;k++)base[k]=initial[k]-85-3*(k==heavy);
        supports=valid_quota=nodes=front=0;insertions(0,radius);
        cout<<"R "<<radius<<' '<<heavy<<' '<<supports<<' '<<valid_quota<<' '<<nodes<<' '<<front<<'\n';
    }
}
