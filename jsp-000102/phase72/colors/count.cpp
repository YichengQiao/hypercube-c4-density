#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;
int tail[192],axis[192],pos[64][6];
vector<array<int,4>> sq;
struct Face{W left,right;};
struct Run{
    int r[192],n,c[192],ref[192],rootId[192],size[64];
    vector<Face> faces;
    long count=0,cuts[3]={},nodes=0;
    W full;
    int root(int i){return r[i]==i?i:r[i]=root(r[i]);}
    void visit(W x,W y,unsigned active){
        nodes++;
        while(true){
            W old=x|y;
            for(auto [u,v]:faces){
                if(((x&u)||(y&v))&&((x&v)||(y&u)))continue;
                W rem=(u|v)&~(x|y);
                if(!rem)return;
                if(!(rem&(rem-1))){
                    if((x&u)||(y&v)){x|=rem&v;y|=rem&u;}
                    else {x|=rem&u;y|=rem&v;}
                }
            }
            if(old==(x|y))break;
        }
        W left=full&~(x|y);int free=0;
        for(W a=left;a;a&=a-1)free+=size[countr_zero(a)];
        for(int i=0;i<3;i++)if((active>>i&1)&&free<=20-6*i){cuts[i]++;active^=1u<<i;}
        if(!left){count++;return;}
        W bit=left&-left;
        visit(x|bit,y,active);visit(x,y|bit,active);
    }
    Run(string word){
        for(int i=0;i<192;i++){
            int z=word[i]-48;r[i]=i;c[i]=popcount((unsigned)z);ref[i]=z&1;
        }
        vector<vector<int>> f;
        for(auto row:sq){
            bool all=true;vector<int> seq;
            for(auto i:row){if(!c[i])all=false;if(c[i]==1)seq.push_back(i);}
            if(all){assert(seq.size()>=2);f.push_back(seq);}
        }
        while(true){
            bool change=false;
            for(auto &v:f){
                set<int> vars;
                for(int i:v)vars.insert(2*root(i)+ref[i]);
                if(vars.size()==2 && *vars.begin()/2!=*vars.rbegin()/2){
                    assert((*vars.begin()&1)!=(*vars.rbegin()&1));
                    r[*vars.rbegin()/2]=*vars.begin()/2;change=true;
                }
            }
            if(!change)break;
        }
        map<int,int> k;
        for(int i=0;i<192;i++)if(c[i]==1)k[root(i)]++;
        vector<pair<int,int>> rank;for(auto [x,y]:k)rank.push_back({-y,x});
        sort(rank.begin(),rank.end());
        n=rank.size();assert(n<=63);
        for(int i=0;i<n;i++){size[i]=-rank[i].first;rootId[rank[i].second]=i;}
        full=(1ull<<n)-1;
        set<pair<W,W>> unique;
        for(auto&v:f){
            W a[2]={};
            for(auto i:v)a[ref[i]]|=1ull<<rootId[root(i)];
            assert(a[0]&&a[1]);
            if(!(a[0]&a[1]))unique.insert(minmax(a[0],a[1]));
        }
        for(auto [u,v]:unique)faces.push_back({u,v});
        visit(1,0,7);
    }
};
int main(){
    int n=0;for(int x=0;x<64;x++)for(int i=0;i<6;i++)if(!(x>>i&1)){
        tail[n]=x;axis[n]=i;pos[x][i]=pos[x^(1<<i)][i]=n++;
    }
    for(int x=0;x<64;x++)for(int i=0;i<6;i++)for(int j=0;j<i;j++)
      if(!(x&((1<<i)+(1<<j))))sq.push_back({pos[x][i],pos[x][j],pos[x^(1<<i)][j],pos[x^(1<<j)][i]});
    int id;string val;
    while(cin>>id>>val){
        Run t(val);
        cout<<id<<" "<<t.n<<" "<<t.nodes<<" "<<t.count;
        for(auto v:t.cuts)cout<<" "<<v;
        cout<<endl;
    }
}
