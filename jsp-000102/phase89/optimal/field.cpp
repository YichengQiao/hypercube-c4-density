// Audit possible full-square subsets by direct physical boundary-word constraints.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int split_depth=0;
int pc(int v){return popcount(unsigned(v));}
int lowq(int lo,int hi){int d=clamp(5,lo,hi);return (d-5)*(d-6)/2;}
struct Links{
    array<unsigned char,256> parent,sign{};
    Links(){for(int i=0;i<256;i++)parent[i]=i;}
    pair<int,int> find(int a){
        if(parent[a]==a)return {a,0};
        auto [p,z]=find(parent[a]);sign[a]^=z;parent[a]=p;return {p,sign[a]};
    }
    int value(int x,int j){
        auto [u,a]=find(x);auto [v,b]=find(x^(1<<j));
        return u==v?(a^b^(pc(x>>(j+1))%2)):-1;
    }
    int pin(int x,int j,int bit){
        auto [u,a]=find(x);auto [v,b]=find(x^(1<<j));
        int z=a^b^bit^(pc(x>>(j+1))%2);
        if(u==v)return z?-1:0;
        parent[v]=u;sign[v]=z;return 1;
    }
};
struct F{array<int,4> edge;int S=0;int lift=0;};
struct Case{int block[15];
    array<int,15> sw;vector<F> faces;array<int,2048> st;int mask=0,r;
    int forced=0,room=0;array<int,256> plus{},minus{};vector<int> candidates;vector<int> opts;
    long long leaf=0;
    Case(const array<int,15>& w, int D):sw(w){
        st.fill(-1);for(int j=0;j<15;j++)st[w[j]]=j;
        int defects=0;
        for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int x=0;x<256;x++)
            if(!(x&(1<<i|1<<j))){
                F f{{8*x+i,8*(x^(1<<i))+j,8*(x^(1<<j))+i,8*x+j}};
                for(int t=0;t<4;t++)if(st[f.edge[t]]>=0){f.S|=1<<t;f.lift|=1<<st[f.edge[t]];}
                if(f.S)faces.push_back(f);defects+=pc(f.S)%2;
            }
        assert(defects==D);
    }
    bool test(Links l,int left,int depth){
        // left = number of chosen full squares minus 1+3r.
        leaf++;
        for(int round=0;round<257;round++){
            int changed=0,zmo=0,opp=0,zmax=0;
            for(int j=0;j<int(faces.size());j++){
                const auto& f=faces[j];int yes=0,no=0;
                for(int a=0;a<4;a++){int e=f.edge[a],b=l.value(e/8,e%8);
                    if(b==0)no|=1<<a;if(b==1)yes|=1<<a;}
                int both=15,either=0,mg=-5,mo=1;
                for(int h:{1,2,4,8,7,11,13,14}){
                    if((h&no)||(yes&~h))continue;int g=h^f.S,u=h|f.S;
                    if(g==15 || (u==15)!=bool(opts[j]))continue;
                    int o=(u==5||u==10);if(o>left)continue;
                    mo=min(mo,o);mg=max(mg,int(g==0)-int(g==5||g==10));both&=h;either|=h;
                }
                if(mg==-5)return false;opp+=mo;zmo+=mg;zmax+=(mg==1);
                for(int a=0;a<4;a++)if((both>>a&1)||!(either>>a&1)){
                    int e=f.edge[a],c=l.pin(e/8,e%8,both>>a&1);if(c<0)return false;changed+=c;}
            }
            if(opp>left || zmo<1)return false;
            int qU=0,qG=0,qH[2]{};array<array<int,5>,256> row{};
            for(int x=0;x<256;x++){
                int yes=0,no=0;for(int i=0;i<8;i++){
                    int s=l.value(x,i);yes+=s==1;no+=s==0;}
                int a=plus[x],b=minus[x],lo=yes,hi=8-no;
                const int u=lowq(lo+a,hi+a),g=lowq(lo+a-b,hi+a-b),h=lowq(lo,hi);
                qU+=u;qG+=g;qH[pc(x)%2]+=h;row[x]={lo,hi,u,g,h};
            }
            const int K=22-3*r;
            if(qU+opp>left || qG>=zmo || max(qH[0],qH[1])>K)return false;
            for(int x=0;x<256;x++){
                auto [lo,hi,u,g,h]=row[x];int li=9,ui=-1;
                int a=plus[x],b=minus[x];
                for(int d=lo;d<=hi;d++){
                    if(qU+opp-u+lowq(d+a,d+a)>left || qG-g+lowq(d+a-b,d+a-b)>=zmo ||
                       qH[pc(x)%2]-h+lowq(d,d)>K)continue;
                    li=min(li,d);ui=max(ui,d);
                }
                if(li>ui)return false;
                row[x][0]=li;row[x][1]=ui;
                if(lo==ui || hi==li)for(int j=0;j<8;j++)if(l.value(x,j)<0){
                    int c=l.pin(x,j,lo!=ui);if(c<0)return false;changed+=c;}
            }
            
            for(int x=0;x<256;x++)if(plus[x]+minus[x]){
                int mi=0,ma=0;
                for(int i=0;i<8;i++){
                    int y=x^(1<<i), a=l.value(x,i);
                    int b=row[y][0]-5,c=row[y][1]-5;
                    mi+=a==-1?min(-c,b):a?b:-c;
                    ma+=a==-1?max(-b,c):a?c:-b;
                }
                if(12-2*row[x][0]<mi||12-2*row[x][1]>ma)return false;
            }

            for(int p=0;p<15;p++)if(!(mask>>p&1)){
               int x=sw[p]/8,k=sw[p]%8,y=x^(1<<k);
               int nil=0,nmax=0;
               for(int j=0;j<8;j++)if(k!=j){
                  int a=l.value(x,j),b=l.value(y,j);
                  nil+=!a&&!b; nmax+=a!=1&&b!=1;
               }
               if(row[x][0]+row[y][0]+nil>7+block[p]||row[x][1]+row[y][1]+nmax<7+block[p])return false;
            }
            if(!changed){
                if(depth<=0)return true;
                int chosen=-1,high=0;array<int,2048> rank{};
                for(const auto& f:faces)for(int e:f.edge){
                    if(l.value(e/8,e%8)<0)rank[e]+=1+pc(f.S);
                }
                for(int e=0;e<2048;e++)if(rank[e]>high){high=rank[e];chosen=e;}
                if(chosen<0)return true;
                for(int b:{0,1}){Links sub=l;assert(sub.pin(chosen/8,chosen%8,b)==1);
                    if(test(sub,left,depth-1))return true;}
                return false;
            }
        }
        return true;
    }
    bool visit(Links l,int k,int left){
        if(k==int(candidates.size())){
        int seen=0,twice=0;fill(block,block+15,0);
        for(auto j:candidates)if(opts[j]){
           int v=faces[j].lift&mask, u=faces[j].lift&~mask;
           if(pc(v)==1){twice|=(seen&v);seen|=v;}
           if(pc(u)==1)++block[countr_zero(unsigned(u))];
        }
        if(mask!=twice)return false;
        bool ok=test(l,left,split_depth);
        return ok;
     }
        int p=candidates[k];auto& f=faces[p];bool variable=pc(f.S)==2;
        // A mixed two-switch square has one selected and one missing source edge
        // on the switched positions. The other two edges are equal by oddness.
        for(int full=1;full>=0;full--){
            if(!full&&(!variable||left==0))continue;
            Links h=l;bool valid=true;
            for(int a=0;a<4;a++)if(!(f.S>>a&1)){
                int e=f.edge[a];if(h.pin(e/8,e%8,full)<0){valid=false;break;}}
            if(!valid)continue;opts[p]=full;
            if(visit(h,k+1,left-!full))return true;
        }
        return false;
    }
    int prep(int m){
        r=pc(m);mask=m;leaf=0;plus.fill(0);minus.fill(0);candidates.clear();opts.assign(faces.size(),0);
        for(int i=0;i<15;i++){
            int x=sw[i]/8,y=x^(1<<(sw[i]%8));auto& counts=(m>>i&1)?minus:plus;counts[x]++;counts[y]++;}
        for(int j=0;j<int(faces.size());j++){int s=faces[j].lift;if((s&m)&&pc(s&~m)%2)candidates.push_back(j);}
        room=candidates.size()-1-3*r;assert(room>=0&&room<=10);return room;
    }
    bool solve(){
        Links l;for(int i=0;i<15;i++)if(l.pin(sw[i]/8,sw[i]%8,mask>>i&1)<0)return false;
        return visit(l,0,room);
    }
};
int main(int argc,char**argv){
    split_depth=stoi(argv[1]); int d; long long n=0,node=0,alive=0;
    while(cin>>d){
        array<int,15>w;for(int&e:w)cin>>e;Case obj(w,d);obj.prep(127);n++;
        if(obj.solve()){alive++;cout<<d;for(int e:w)cout<<' '<<e;cout<<'\n';}
        node+=obj.leaf;
    }
    cerr<<n<<" "<<node<<" "<<alive<<"\n";
}
