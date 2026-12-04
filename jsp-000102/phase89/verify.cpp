// Independent check of prescribed edits in an odd source. No union-find.
#include <array>
#include <vector>
#include <bit>
#include <cassert>
#include <iostream>
#include <algorithm>
#include <cstdint>
using namespace std;
int pc(int a){return popcount(unsigned(a));}
int loc(int v,int j){return 8*(v&~(1<<j))+j;}
using Square=array<int,4>;
vector<Square> square;
array<vector<int>,2048> rays;
int e[15],opp[2048],base[2048];
int q(int d){return (d-5)*(d-6)/2;}
long rows=0,tests=0,survive=0,leaves=0;
struct Word{
    int edit[2048]={},m[1792]={},a[256]={},r[256]={};
    vector<int> through,possible;
    explicit Word(int D){
        for(int i=0;i<15;i++){
            int f=e[i];assert(f>=0&&f<2048&&rays[f].size()==7&&!edit[f]);
            edit[f]=1<<i;
            auto t=i<7?r:a;t[f/8]++;t[opp[f]]++;
            for(int n:rays[f]){if(!m[n])through.push_back(n);m[n]|=edit[f];}
        }
        int c=0;
        for(int n:through){
            int z=m[n];
            c+=pc(z)%2;
            if((z&127)&&pc(z>>7)%2)possible.push_back(n);
        }
        assert(c==D&&D>=57&&possible.size()<=24);
    }
    bool test(int x,int y)const{
        tests++;
        int room=int(possible.size())-22-(x>=0)-(y>=0);
        assert(room>=0);
        array<int,2048>s{}; // 0 unknown, 1 absent, 2 present
        array<int,15>b{};
        for(int i=0;i<15;i++)s[e[i]]=1+(i<7);
        for(int n:possible){
            if(n==x||n==y)continue;
            int M=m[n]&127,A=m[n]^M;
            if(pc(A)==1)b[countr_zero(unsigned(A))]++;
            if(pc(M)==1)b[countr_zero(unsigned(M))]++;
            for(int f:square[n])if(!edit[f])s[f]=2;
        }
        if(*min_element(b.begin(),b.begin()+7)<2)return false;
        for(int n:{x,y})if(n>=0){
            if(pc(m[n])!=2)return false;
            for(int f:square[n])if(!edit[f]){
                if(s[f]==2)return false;
                s[f]=1;
            }
        }
        return field(s,b,room,16);
    }
    bool field(array<int,2048>s,const array<int,15>&b,int room,int depth) const{
        for(;;){
            int queue[256],comp[256]{},p[256]{};
            for(int v=0;v<256;v++)if(!comp[v]){
                comp[v]=v+1;queue[0]=v;int z=1;
                for(int k=0;k<z;k++){
                    int h=queue[k];
                    for(int j=0;j<8;j++){
                        int u=h^(1<<j),f=loc(h,j);
                        if(!s[f])continue;
                        int want=p[h]^base[f]^(s[f]-1);
                        if(comp[u]){
                            if(p[u]!=want)return false;
                        }else{p[u]=want;comp[u]=comp[v];queue[z++]=u;}
                    }
                }
            }
            int U=0,H[2]{},lo[256]{},hi[256]{};
            for(int v=0;v<256;v++){
                int yes=0,no=0;
                for(int j=0;j<8;j++){
                    int u=v^(1<<j);
                    if(comp[v]==comp[u]){
                        int f=loc(v,j),bit=p[v]^p[u]^base[f];
                        s[f]=bit+1;yes+=bit;no+=1-bit;
                    }
                }
                int d=lo[v]=max(yes,4),t=hi[v]=min(7-a[v],8-no);
                if(d>t)return false;
                U+=q(clamp(5,d+a[v],t+a[v]));
                H[pc(v)%2]+=q(clamp(5,d,t));
            }
            if(U>room||H[0]>1||H[1]>1)return false;
            int O=0;
            for(int i=7;i<15;i++){
                int f=e[i],v=f/8,u=opp[f],nil=0;
                for(int j=0;j<8;j++)if(j!=f%8){
                    int g=loc(v,j),h=loc(u,j);
                    if(s[g]==1&&s[h]==1){
                        nil++;O+=!edit[g]&&!edit[h];
                    }
                }
                if(lo[v]+lo[u]+nil>7+b[i])return false;
            }
            if(O+U>room)return false;
            bool fix=false;
            for(int v=0;v<256;v++){
                int h=pc(v)%2,x=lo[v],y=hi[v],t=a[v];
                int spare=room-U-O+q(clamp(5,x+t,y+t)),source=1-H[h]+q(clamp(5,x,y));
                auto bad=[&](int n){return q(n)>source||q(t+n)>spare;};
                while(lo[v]<=y&&bad(lo[v]))lo[v]++;
                while(hi[v]>=x&&bad(hi[v]))hi[v]--;
            }
            for(int i=7;i<15;i++){
                int f=e[i],v=f/8,u=opp[f],mn=0,mx=0;
                for(int j=0;j<8;j++)if(j!=f%8){
                    int g=loc(v,j),h=loc(u,j);
                    mn+=(s[g]==1&&s[h]==1);
                    mx+=(s[g]!=2&&s[h]!=2);
                }
                for(int w:{v,u}){
                    hi[w]=min(hi[w],7+b[i]-mn-lo[w^v^u]);
                    lo[w]=max(lo[w],7+b[i]-mx-hi[w^v^u]);
                }
            }
            for(int v=0;v<256;v++){
                int mn=2*lo[v],mx=2*hi[v],yes=0,no=0;
                for(int j=0;j<8;j++){
                    int u=v^(1<<j),f=loc(v,j),t=s[f];
                    yes+=t==2;no+=t==1;
                    int a=lo[u]-5,b=hi[u]-5;
                    mn+=t==0?min(a,-b):t==1?-b:a;
                    mx+=t==0?max(b,-a):t==1?-a:b;
                }
                if(lo[v]>hi[v]||mn>12||mx<12||yes>hi[v]||8-no<lo[v])return false;
                if(yes==hi[v]||8-no==lo[v]){
                    for(int j=0;j<8;j++){
                        int f=loc(v,j);
                        if(!s[f]){s[f]=1+(yes<hi[v]);fix=true;}
                    }
                }
            }
            int zeros=0,lowerG=1;
            for(int n:through)if(!(m[n]>>7)&&pc(m[n])%2){
                bool empty=true;
                for(int f:square[n])if(!edit[f]&&s[f]==2)empty=false;
                zeros+=empty;
            }
            for(int v=0;v<256;v++){
                int d=a[v]-r[v];
                lowerG+=q(clamp(5,lo[v]+d,hi[v]+d));
            }
            if(lowerG>zeros)return false;
            if(fix)continue;
            if(!depth)return true;
            int weight[2048]={};
            for(int n:through)for(int f:square[n])if(!s[f])weight[f]+=pc(m[n]);
            int at=max_element(weight,weight+2048)-weight;
            if(!weight[at])return true;
            leaves++;
            s[at]=1;if(field(s,b,room,depth-1))return true;
            s[at]=2;return field(s,b,room,depth-1);
        }
    }
    bool run()const{
        int p=int(possible.size());
        if(p<22)return false;
        if(test(-1,-1))return true;
        if(p>22)for(int x:possible)if(test(x,-1))return true;
        if(p>23)for(int x:possible)for(int y:possible)if(x<y&&test(x,y))return true;
        return false;
    }
};
int main(){
    for(int v=0;v<256;v++)for(int j=0;j<8;j++)if(!(v>>j&1)){
        int f=loc(v,j);opp[f]=v^(1<<j);base[f]=pc(v&((1<<j)-1))%2;
        for(int k=j+1;k<8;k++)if(!(v>>k&1)){
            Square w{f,loc(opp[f],k),loc(v^(1<<k),j),loc(v,k)};
            for(int t:w)rays[t].push_back(square.size());
            square.push_back(w);
        }
    }
    assert(square.size()==1792);
    int d;
    while(cin>>d){
        for(int &f:e){cin>>f;assert(cin);}
        rows++;
        if(Word(d).run()){
            survive++;cout<<d;for(int f:e)cout<<' '<<f;cout<<'\n';
        }
    }
    cerr<<rows<<" "<<tests<<" "<<leaves<<" "<<survive<<'\n';
    return survive>0;
}
