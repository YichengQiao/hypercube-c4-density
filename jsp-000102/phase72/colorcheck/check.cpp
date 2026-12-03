// Count orientations by direct signed parity propagation and a #SAT recursion.
#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;
using Quad=array<int,4>;
array<pair<int,int>,192> endpoint;
vector<Quad> all;
vector<array<int,3>> at[192];
void init(){
    int e=0;int edge[64][64];memset(edge,-1,sizeof(edge));
    for(int x=0;x<64;x++)for(int y=x+1;y<64;y++)if(popcount(unsigned(x^y))==1){
        endpoint[e]={x,y};edge[x][y]=edge[y][x]=e++;
    }
    assert(e==192);
    for(int x=0;x<64;x++)for(int y=x+1;y<64;y++)if(edge[x][y]>=0)
       for(int z=y+1;z<64;z++)if(edge[x][z]>=0){
           int v=x^y^z;
           Quad l={edge[x][y],edge[x][z],edge[z][v],edge[y][v]};
           all.push_back(l);
           for(int i=0;i<4;i++)at[l[i]].push_back({l[(i+1)%4],l[(i+2)%4],l[(i+3)%4]});
       }
    assert(all.size()==240);
}
struct Clause{W p,n;};
struct Census{
    int trit[192],ref[192],lit[192];bool usable[192];
    int id[192],n;
    vector<Clause> cnf;
    int repr(int a){
        int p=a/2;
        if(lit[p]!=2*p)lit[p]=repr(lit[p]);
        return lit[p]^(a&1);
    }
    void reduce(){
        bool repeat;
        do{
            repeat=false;
            for(auto &f:all){
                int s[4],k=0;
                for(int t:f){
                    if(trit[t]==0){k=0;break;}
                    if(trit[t]==1){
                        int r=repr(2*t);
                        if(find(s,s+k,r)==s+k)s[k++]=r;
                    }
                }
                if(k==2&&s[0]/2!=s[1]/2){
                    lit[s[0]/2]=s[1]^(s[0]&1)^1;
                    repeat=true;
                }
            }
        }while(repeat);
        n=0;fill_n(id,192,-1);
        for(int e=0;e<192;e++)if(trit[e]==1){
            int t=repr(2*e);
            if(id[t/2]<0)id[t/2]=n++;
        }
        assert(n>0&&n<64);
    }
    void addColor(Clause&l,int e,int color){
        int t=repr(2*e);
        ((color^(t&1))?l.p:l.n)|=W(1)<<id[t/2];
    }
    void legal(){
        for(auto &f:all){
            Clause v{};bool empty=false;
            for(int e:f){
                if(trit[e]==0)empty=true;
                if(trit[e]==1)addColor(v,e,0);
            }
            if(!empty&&!(v.p&v.n)){
                cnf.push_back(v);cnf.push_back({v.n,v.p});
            }
        }
    }
    // "e has colour c OR at least one physical square blocks the addition".
    // Each blocker is a conjunction. Distribute the disjunction into signed clauses.
    void maximal(int e,int c){
        if(trit[e]==2||(!usable[e]&&trit[e]==1))return;
        Clause first{};
        if(trit[e]==1)addColor(first,e,c);
        Clause opts[5];int m=0;
        for(const auto &q:at[e]){
            Clause item{};bool vacant=false;
            for(int k:q){
                if(trit[k]==0)vacant=true;
                if(trit[k]==1)addColor(item,k,c);
            }
            if(vacant||(item.p&item.n)||(first.p&item.p)||(first.n&item.n))continue;
            item.p&=~first.n;item.n&=~first.p;
            if(!(item.p|item.n))return;
            opts[m++]=item;
        }
        auto emit=[&](auto&&self, Clause a,int j)->void{
            if(j==m){cnf.push_back(a);return;}
            auto [p,b]=opts[j];
            if((p&a.p)||(b&a.n)){self(self,a,j+1);return;}
            for(W z=p&~a.n;z;z&=z-1)self(self,{a.p|(z&-z),a.n},j+1);
            for(W z=b&~a.p;z;z&=z-1)self(self,{a.p,a.n|(z&-z)},j+1);
        };
        emit(emit,first,0);
    }
    W solve(W yes,W no)const{
        W branch;
        for(;;){
            W ready=yes|no;
            branch=0;
            for(auto l:cnf){
                if((yes&l.p)|(no&l.n))continue;
                W left=(l.p|l.n)&~(yes|no);
                if(!left)return 0;
                if(!(left&(left-1))){
                    yes|=left&l.p;no|=left&l.n;
                }else if(!branch)branch=left&-left;
            }
            if((yes|no)==ready)break;
        }
        if(!branch)return W(1)<<(n-popcount(yes|no));
        return solve(yes|branch,no)+solve(yes,no|branch);
    }
    W count(W h,const W *words){
        int edges=0;
        for(int i=0;i<192;i++){
            int q=(words[i/32]>>(2*(i%32)))&3;
            ref[i]=q;trit[i]=popcount(unsigned(q));lit[i]=i*2;
            auto [x,y]=endpoint[i];usable[i]=((h>>x)|(h>>y))&1;
            assert(usable[i]||q!=3);edges+=trit[i];
        }
        assert(popcount(h)==12&&edges==246);
        for(auto f:all)assert(!(ref[f[0]]&ref[f[1]]&ref[f[2]]&ref[f[3]]));
        reduce();
        // Prioritize the most restrictive blockers.
        for(int i=0;i<192;i++)for(int c=0;c<2;c++)maximal(i,c);
        legal();
        return solve(1,0);
    }
};
int main(){
    init();W row[7];
    while(cin.read((char*)row,sizeof(row))){
        Census obj;
        W answer=obj.count(row[0],row+1);
        cout.write((char*)&answer,sizeof(answer));
    }
    assert(!cin.gcount());
}
