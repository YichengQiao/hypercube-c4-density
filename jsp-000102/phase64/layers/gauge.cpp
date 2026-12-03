#include "matching.hpp"
#include <map>
#include <set>
#include <cstdlib>
#include <tuple>
using Profile=array<signed char,7>;
using Code=uint32_t;
struct Entry {Profile p;Code word;unsigned char n,k;};
std::array<Bank,128> incident;
struct Orbit {
    Bank base;int radius;std::vector<Bank> defects;std::vector<Entry> reps;
    long long all=0,legal=0;std::map<int,long long> weights;
    bool allow_dirty=false;
    bool clean(const Bank& w){
        for(auto& face:defects){bool full=true;for(int i=0;i<7;i++)if((face[i]&w[i])!=face[i]){full=false;break;}if(full)return false;}
        return true;
    }
    Orbit(Bank in,int r):base(in),radius(r){
        for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int x=0;x<128;x++)if(!(x&(1<<i|1<<j))){
            Bank f{};f[i]=incident[x][i]|incident[x^(1<<j)][i];f[j]=incident[x][j]|incident[x^(1<<i)][j];
            int n=popcount(f[i]&in[i])+popcount(f[j]&in[j]);assert(n<4);if(n%2==0)defects.push_back(f);
        }
    }
    void generate(Bank& w,Code code,int k,int start,int min_edges,bool keep){
        int e=0;Profile ds;for(int d=0;d<7;d++){ds[d]=popcount(w[d]);e+=ds[d];}
        ++all;
        if(e>=min_edges&&(allow_dirty||clean(w))){legal++;weights[e]++;if(keep)reps.push_back({ds,code,(unsigned char)(e-260),(unsigned char)k});}
        if(k==radius)return;
        for(int v=start;v<128;v++){
            for(int d=0;d<7;d++)w[d]^=incident[v][d];
            generate(w,(code<<7)|v,k+1,v+1,min_edges,keep);
            for(int d=0;d<7;d++)w[d]^=incident[v][d];
        }
    }
    Bank graph(Code code,int k){auto w=base;while(k--){int x=code&127;code>>=7;for(int d=0;d<7;d++)w[d]^=incident[x][d];}return w;}
};
int main(int argc,char**argv){
    int r=atoi(argv[1]);bool scan=argc>2;assert(r>=0&&r<=4);
    for(int x=0;x<128;x++)for(int d=0;d<7;d++){
        int v=popcount((unsigned)x)%2?x^(1<<d):x;incident[x][d]=U(1)<<(v&63);
    }
    Bank a,b;for(auto& c:a)cin>>c;for(auto& c:b)cin>>c;
    Orbit A(a,r),B(b,r);
    for(auto g:{&A,&B}){
        Bank w=g->base;g->generate(w,0,0,0,294,false);
        cout<<"G "<<g->all<<' '<<g->legal<<' '<<g->defects.size();
        for(auto t:g->weights)cout<<' '<<t.first<<' '<<t.second;cout<<'\n';
    }
    int loA=598-B.weights.rbegin()->first,loB=598-A.weights.rbegin()->first;
    A.generate(a,0,0,0,loA,true);B.generate(b,0,0,0,loB,true);
    std::map<Profile,std::vector<Entry>> groups;for(auto t:B.reps)groups[t.p].push_back(t);
    long long count=0;int best=65,non=65;std::array<long long,65> hist{};std::vector<int> witness,away;
    for(auto s:A.reps)for(int h=0;h<7;h++){
        Profile wanted;for(int d=0;d<7;d++)wanted[d]=(d==h?88:85)-s.p[d];
        auto p=groups.find(wanted);if(p==groups.end())continue;
        count+=p->second.size();if(!scan)continue;
        auto left=A.graph(s.word,s.k);
        for(auto t:p->second){
            int n=matching(left,B.graph(t.word,t.k),65);
            hist[n]++;
            if(n<best){best=n;witness={int(s.word),s.k,int(t.word),t.k,h};}
            if((s.k||t.k)&&n<non){non=n;away={int(s.word),s.k,int(t.word),t.k,h};}
        }
    }
    cout<<"P "<<loA<<' '<<loB<<' '<<A.reps.size()<<' '<<B.reps.size()<<' '<<count<<' '<<best<<' '<<non;for(int a:witness)cout<<' '<<a;for(int a:away)cout<<' '<<a;cout<<'\n';
    cout<<"H";for(int i=0;i<65;i++)if(hist[i])cout<<' '<<i<<' '<<hist[i];cout<<'\n';
    std::map<Profile,int> iso;
    for(auto t:B.reps){auto p=t.p;sort(p.begin(),p.end());iso[p]++;}
    long long marked=0,total=0;
    for(auto s:A.reps)for(int h=0;h<7;h++){
        Profile wanted;for(int d=0;d<7;d++)wanted[d]=(d==h?88:85)-s.p[d];sort(wanted.begin(),wanted.end());
        auto it=iso.find(wanted);if(it==iso.end())continue;
        int mult=1,repeated=0,last=-1;
        for(int v:wanted){repeated=(last==v?repeated+1:1);last=v;mult*=repeated;}
        marked+=it->second;total+=128LL*mult*it->second;
    }
    cout<<"I "<<marked<<' '<<total<<'\n';
    if(argc>3)for(auto g:{&A,&B}){
        cout<<"X "<<g->reps.size()<<'\n';
        for(auto s:g->reps){cout<<s.word<<' '<<int(s.k);for(auto c:g->graph(s.word,s.k))cout<<' '<<c;cout<<'\n';}
    }
    return 0;
}
