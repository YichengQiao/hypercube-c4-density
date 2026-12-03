#include "matching.hpp"
#include <map>
#include <string>
using Profile=array<int,7>;
struct Group{Bank base;Profile final;int n,word,k,loss;vector<int> flips;};
struct Output{long long total=0,groups=0,fine=0,below=0;int value;array<int,10>w{};};
Bank flip(Bank g,int f){if(f!=448)g[f>>6]^=U(1)<<(f&63);return g;}
int main(int argc,char**argv){
    assert(argc==3);int n=stoi(argv[1]),floor=stoi(argv[2]);vector<Group> layer[2];
    for(int side=0;side<2;side++){
        string mark;int count;cin>>mark>>count;assert(mark=="X");
        auto& v=layer[side];while(count--){
            int w,k,f;Bank g;Profile p;cin>>w>>k>>f;int e=0;
            for(int d=0;d<7;d++){cin>>g[d];p[d]=popcount(g[d]);e+=p[d];}
            if(e!=(side?598-n:n))continue;
            int loss=f!=448&&!(g[f>>6]&(U(1)<<(f&63)));
            auto base=flip(g,f);
            if(v.empty()||v.back().final!=p||v.back().word!=w||v.back().k!=k)v.push_back({base,p,e,w,k,loss,{}});
            assert(v.back().base==base&&v.back().loss==loss);v.back().flips.push_back(f);
        }
    }
    int rev=layer[0].size()<layer[1].size();auto& left=layer[rev];auto& right=layer[1-rev];
    map<Profile,vector<pair<int,int>>> by;
    for(int i=0;i<(int)left.size();i++)for(int h=0;h<7;h++){Profile p;for(int d=0;d<7;d++)p[d]=85+3*(d==h)-left[i].final[d];by[p].emplace_back(i,h);}
    Output out{};out.value=floor;
    Profile p{0,1,2,3,4,5,6};int pi=0;
    do{
        array<int,64> loc;
        for(int x=0;x<64;x++){int v=x|((popcount((unsigned)x)&1)<<6),a=0;for(int d=0;d<7;d++)a|=(v>>d&1)<<p[d];loc[x]=a&63;}
        for(auto& R:right){
            Profile q;for(int d=0;d<7;d++)q[p[d]]=R.final[d];auto pos=by.find(q);if(pos==by.end())continue;
            Bank even{},odd{};for(int d=0;d<7;d++){U b=R.base[d];while(b){int x=countr_zero(b);b&=b-1;even[p[d]]|=U(1)<<loc[x];}}
            for(int d=0;d<7;d++)odd[d]=movebit(even[d],d);
            for(int z=0;z<64;z++){int gray=z^(z>>1);if(z)for(int d=0;d<7;d++){int c=countr_zero((unsigned)z);even[d]=movebit(even[d],c);odd[d]=movebit(odd[d],c);}
                for(int s=0;s<2;s++){auto& B=s?odd:even;int tr=gray|((s^(popcount((unsigned)gray)&1))<<6);
                    for(auto [i,h]:pos->second){auto& L=left[i];auto multiplicity=L.flips.size()*R.flips.size();out.total+=multiplicity;out.groups++;
                        int limit=floor+L.loss+R.loss;if(matching(L.base,B,limit)>=limit)continue;
                        out.fine+=multiplicity;
                        for(int rf:R.flips){int t=448;
                           if(rf!=448){int d=p[rf>>6];t=64*d+(loc[rf&63]^gray^(s?((1<<d)&63):0));}
                           Bank BB=flip(B,t);
                           for(int lf:L.flips){int m=matching(flip(L.base,lf),BB,floor);if(m>=floor)continue;
                               out.below++;if(m<out.value){out.value=m;out.w={L.word,L.k,lf,R.word,R.k,rf,pi,tr,h,rev};}
                           }
                        }
                    }
                }
            }
        }++pi;
    }while(next_permutation(p.begin(),p.end()));
    cout<<n<<' '<<floor<<' '<<out.total<<' '<<out.groups<<' '<<out.fine<<' '<<out.below<<' '<<out.value;
    for(int a:out.w)cout<<' '<<a;cout<<'\n';
}
