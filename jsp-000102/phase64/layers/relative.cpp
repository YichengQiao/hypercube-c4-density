#include "matching.hpp"
#include <map>
#include <numeric>
#include <string>
using P=array<int,7>;
struct Layer {int word,k,flip;Bank g;P count;int n;};
struct Result {int best=65;long long positions=0,ties=0;array<int,6>w{};};
int main(int argc,char**argv){
 vector<Layer> layers[2];string tag;int size;
 for(auto& list:layers){
    cin>>tag>>size;assert(tag=="X");while(size--){Layer x{};cin>>x.word>>x.k;x.flip=448;if(argc>1)cin>>x.flip;
       for(int d=0;d<7;d++){cin>>x.g[d];x.count[d]=popcount(x.g[d]);x.n+=x.count[d];}
       list.push_back(x);}
 }
 map<pair<int,int>,Result> out;
 for(int n=290;n<=308;n++){
    if(argc>2&&string(argv[2]).find(","+to_string(n)+",")==string::npos)continue;
    if(none_of(layers[0].begin(),layers[0].end(),[&](const Layer& x){return x.n==n;})||
       none_of(layers[1].begin(),layers[1].end(),[&](const Layer& x){return x.n==598-n;}))continue;
    int rev=n>299;auto& left=layers[rev];auto& moving=layers[1-rev];
    int want=rev?598-n:n;map<P,vector<pair<int,int>>> by;
    vector<int> valid;
    for(int i=0;i<(int)left.size();i++)if(left[i].n==want)for(int h=0;h<7;h++){
       P p;for(int d=0;d<7;d++)p[d]=85+3*(d==h)-left[i].count[d];by[p].emplace_back(i,h);}
    for(int j=0;j<(int)moving.size();j++)if(moving[j].n==598-want)valid.push_back(j);
    P perm{0,1,2,3,4,5,6};int pi=0;array<Result*,3> results;
    for(int c=0;c<3;c++)results[c]=&out[{n,c}];
 do{
    array<int,64> loc;for(int x=0;x<64;x++){int v=x|((popcount((unsigned)x)&1)<<6),z=0;
       for(int d=0;d<7;d++)z|=((v>>d)&1)<<perm[d];loc[x]=z&63;}
    for(int j:valid){
       auto& right=moving[j];P p;
       for(int d=0;d<7;d++)p[perm[d]]=right.count[d];
       auto ptr=by.find(p);if(ptr==by.end())continue;
       Bank even{},odd;
       for(int d=0;d<7;d++){U bits=right.g[d];while(bits){even[perm[d]]|=U(1)<<loc[countr_zero(bits)];bits&=bits-1;}}
       for(int d=0;d<7;d++)odd[d]=movebit(even[d],d);
       int changed=right.flip!=448;
       for(int z=0;z<64;z++){
          if(z)for(int d=0;d<7;d++){even[d]=movebit(even[d],countr_zero((unsigned)z));odd[d]=movebit(odd[d],countr_zero((unsigned)z));}
          int gray=z^(z>>1);
          for(int parity=0;parity<2;parity++){
             auto& g=parity?odd:even;int tr=gray|((parity^(popcount((unsigned)gray)&1))<<6);
             for(auto [i,h]:ptr->second){auto& r=*results[changed+(left[i].flip!=448)];int m=matching(left[i].g,g,r.best+1);r.positions++;
                if(m<r.best){r.best=m;r.ties=0;r.w={i,j,pi,tr,h,rev};}
                r.ties+=m==r.best;
             }
          }
       }
    }
    ++pi;
 }while(next_permutation(perm.begin(),perm.end()));
 }
 for(auto [key,r]:out)if(r.positions){cout<<"R "<<key.first<<' '<<key.second<<' '<<r.positions<<' '<<r.best<<' '<<r.ties;for(auto x:r.w)cout<<' '<<x;cout<<'\n';}
}
