#include "../layers/matching.hpp"
#include <numeric>
#include <map>
using Counts=array<int,7>;
const Counts quota={43,43,43,39,39,39,50};
long long choose(int n,int k){long long v=1;for(int i=1;i<=k;i++)v=v*(n-i+1)/i;return v;}
struct Record{int best=65,idx=-1,pi=-1,tr=-1;Bank output{};long long placements=0,completions=0,nodes=0;};
void improve(const Bank& F,Bank g,Counts q,Record& r,int parent,int pi,int tr){
    int rem=accumulate(q.begin(),q.end(),0);
    // If this matching is already large enough, even deleting all rem edges cannot help.
    Bank cert;int m=matching(F,g,r.best+rem,&cert);r.nodes++;
    if(m-rem>=r.best)return;
    if(m<r.best){
        Bank clean=g;for(int d=0;d<7;d++)for(int t=0;t<q[d];t++)clean[d]&=clean[d]-1;
        int exact=matching(F,clean,65);
        if(exact<r.best){r.best=exact;r.idx=parent;r.pi=pi;r.tr=tr;r.output=clean;}
        if(m-rem>=r.best)return;
    }
    for(int d=0;d<7;d++)if(q[d]){
        --q[d];U bits=cert[d];while(bits){
           U bit=bits&-bits;bits^=bit;g[d]^=bit;improve(F,g,q,r,parent,pi,tr);g[d]^=bit;
           if(m-rem>=r.best){++q[d];return;}
        }++q[d];
    }
}
int main(){
    int a,b;cin>>a>>b;vector<Bank> fixed(a),parent(b);for(auto& w:fixed)for(auto& e:w)cin>>e;
    for(auto& w:parent)for(auto& e:w)cin>>e;
    vector<Record> rec(a);Counts p{0,1,2,3,4,5,6};int pi=0;
    do{
        array<int,64> loc;for(int x=0;x<64;x++){int v=x|((popcount((unsigned)x)&1)<<6),z=0;for(int d=0;d<7;d++)z|=((v>>d)&1)<<p[d];loc[x]=z&63;}
        for(int i=0;i<b;i++){
            Counts q;long long product=1;bool ok=true;for(int d=0;d<7;d++){
               int v=popcount(parent[i][d]),j=p[d];q[j]=v-quota[j];
               if(q[j]<0){ok=false;break;}product*=choose(v,q[j]);}
            if(!ok)continue;
            Bank even{},odd;
            for(int d=0;d<7;d++){U bits=parent[i][d];while(bits){even[p[d]]|=U(1)<<loc[countr_zero(bits)];bits&=bits-1;}}
            for(int d=0;d<7;d++)odd[d]=movebit(even[d],d);
            for(int z=0;z<64;z++){
                if(z)for(int d=0;d<7;d++){int v=countr_zero((unsigned)z);even[d]=movebit(even[d],v);odd[d]=movebit(odd[d],v);}
                int gray=z^(z>>1);
                for(int s=0;s<2;s++){int tr=gray|((s^(popcount((unsigned)gray)&1))<<6);
                    for(int j=0;j<a;j++){rec[j].placements++;rec[j].completions+=product;improve(fixed[j],s?odd:even,q,rec[j],i,pi,tr);}
                }
            }
        }++pi;
    }while(next_permutation(p.begin(),p.end()));
    for(int j=0;j<a;j++){auto r=rec[j];cout<<j<<' '<<r.best<<' '<<r.placements<<' '<<r.completions<<' '<<r.nodes<<' '<<r.idx<<' '<<r.pi<<' '<<r.tr;for(U w:r.output)cout<<' '<<w;cout<<'\n';}
}
