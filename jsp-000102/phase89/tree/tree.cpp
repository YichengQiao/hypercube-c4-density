// Direct placements at four vertical sites with three internal links.
#include <array>
#include <bit>
#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
using Vec=array<int,7>;
int id(int x,int a){return (x&~(1<<a))*8+a;}
int pc(int x){return popcount(unsigned(x));}
struct Entry{int c;Vec balance;};
int main(int argc,char**argv){
 for(auto points:{array{0,1,2,4},array{0,1,3,7}}){
    array<int,4> roots{};
    Vec dirs{},rd{};
    int addr[22],rho=0;
    int inc[1024]{};
    for(int k=0;k<4;k++){
        int x=points[k];
        for(int j=0;j<7;j++)if(find(points.begin(),points.end(),x^(1<<j))==points.end()){
            rd[j]++;addr[rho]=id(x,j);
            inc[id(x,j)]=1<<rho;
            roots[k]|=1<<rho;dirs[j]|=1<<rho;rho++;
        }
    }
    assert(rho==22);
    struct Face{int m,j,k;};
    vector<Face> fs;
    for(int x=0;x<128;x++)for(int j=0;j<7;j++)for(int k=j+1;k<7;k++)if(!(x&(1<<j|1<<k))){
        int m=inc[id(x,j)]|inc[id(x,k)]|inc[id(x^(1<<j),k)]|inc[id(x^(1<<k),j)];
        assert(!(pc(m)%2));
        if(m)fs.push_back({m,j,k});
    }
    int N=1<<rho;
    vector<Entry> info(N);
    vector<int> B;
    for(int S=1;S<N;S++){
        int s=pc(S);
        bool order=true;
        int last=17;
        for(int j=3;j<7;j++){
            int r=0;
            for(int k=0;k<4;k++)if(roots[k]&S&dirs[j])r|=1<<k;
            if(r>last)order=false;
            last=r;
        }
        auto &e=info[S];e.c=-1;
        if(s<3||s>8||(s>=6&&!order&&argc==1))continue;
        if(any_of(roots.begin(),roots.end(),[&](int r){return pc(r&S)>2;}))continue;
        e.c=0;
        for(int j=0;j<7;j++)e.balance[j]=4*pc(S&dirs[j]);
        for(auto [m,j,k]:fs){
            int z=pc(m&S)/2;e.c+=z;
            e.balance[j]-=2*z;e.balance[k]-=2*z;
        }
        if(s>=6)B.push_back(S);
    }
    long checks=0,pass=0;
    for(int Y:B){
        int c=10-info[Y].c,req=11-pc(Y),avail=(N-1)^Y;
        if(c<0)continue;
        for(int X=avail;X;X=(X-1)&avail){
            if(pc(X)!=req||info[X].c!=c)continue;
            checks++;
            bool ok=true;
            for(int j=0;j<7;j++)if(info[X].balance[j]+info[Y].balance[j]+rd[j]<0)ok=false;
            if(!ok)continue;
            pass++;
            for(int i=0;i<22;i++){
                if(X>>i&1)cout<<addr[i]<<" ";
                if(Y>>i&1)cout<<addr[i]+1024<<" ";
            }
            for(int x:points)cout<<id(x,7)<<" ";
            cout<<'\n';
        }
    }
    cerr<<B.size()<<" "<<checks<<" "<<pass<<endl;
 }
}
