// Physical join of the 4-hole and 8-hole prisms along a least ordinary coordinate.
#include "../../phase67/construction/matching.hpp"
#include <map>
#include <set>

using Cube = array<uint32_t,6>;
using Key = array<unsigned,6>;

unsigned slot(unsigned x,int d) {
    return (x&((1u<<d)-1)) | ((x>>(d+1))<<d);
}
Bank packed(const Cube& g) {
    Bank b{};
    for(unsigned x=0;x<64;x++) if(popcount(x)%2==0)
        for(int d=0;d<6;d++) if((g[d]>>slot(x,d))&1)
            b[d]|=1ULL<<x;
    return b;
}
struct Stats {
    uint64_t total=0; array<uint64_t,33> counts{};
    set<int> rootIDs,farIDs;
    Cube first,second; int best=33;
};
void enumerate(unsigned left, U chosen, U out, const array<U,64>& nei, const array<U,64>& partner, U matched, int lowerID,const Cube& chart) {
    // out is the set already excluded. A chosen site excludes its neighbors.
    // An excluded matched site forces its mate into the independent set.
    U old=0;while(old!=chosen){
        old=chosen;
        for(U a=chosen;a;a&=a-1)out|=nei[countr_zero(a)];
        if((chosen&out)||(out&~matched))return;
        for(U a=out;a;a&=a-1)chosen|=partner[countr_zero(a)];
    }
    if(chosen&out)return;
    U rest=matched&~(chosen|out);
    if(!rest) {
        assert(popcount(chosen)==38);
        cout<<"S "<<lowerID<<" ";for(auto e:chart)cout<<e<<" ";cout<<chosen<<"\n";
        return;
    }
    unsigned x=countr_zero(rest);
    enumerate(left+1,chosen|(1ULL<<x),out,nei,partner,matched,lowerID,chart);
    enumerate(left+1,chosen|partner[x],out,nei,partner,matched,lowerID,chart);
}
void join(int id,const Bank& a,const Bank& b,const Cube& chart) {
    Bank m;int n=matching(a,b,33,&m);assert(n==26);
    array<U,64> links{},mate{};U used=0;
    for(int j=0;j<6;j++){
        for(U s=a[j]&b[j];s;s&=s-1){unsigned x=countr_zero(s),y=x^(1u<<j);links[x]|=1ULL<<y;links[y]|=1ULL<<x;}
        for(U s=m[j];s;s&=s-1){unsigned x=countr_zero(s),y=x^(1u<<j);mate[x]=1ULL<<y;mate[y]=1ULL<<x;used|=(1ULL<<x)|(1ULL<<y);}
    }
    enumerate(0,~used,0,links,mate,used,id,chart);
}
int main(int argc,char**) {
    unsigned H; int nr,nu,np; cin>>H>>nr>>nu>>np;
    vector<Cube> roots(nr),upper(nu);
    for(auto& g:roots) for(auto& a:g) cin>>a;
    for(auto& g:upper) for(auto& a:g) cin>>a;
    set<Key> filter;
    for(int i=0;i<np;i++){Key v; for(auto& z:v)cin>>z;filter.insert(v);}
    vector<Bank> lower;for(auto& q:roots) {
        assert(~q[5]==H);lower.push_back(packed(q));
    }
    set<Cube> images;map<array<int,5>,Stats> results;
    array<int,6> p{0,1,2,3,4,5};
    for(int at=0;at<nu;at++) {
        auto g=upper[at];
        do {
            const int dr=find(p.begin(),p.end(),5)-p.begin();
            if(popcount(g[dr])!=24)continue;
            array<unsigned,64> perm{};for(unsigned x=1;x<64;x++)
                perm[x]=perm[x&(x-1)]|(1u<<p[countr_zero(x)]);
            Cube zero{};
            for(int j=0;j<6;j++) for(unsigned x=0;x<64;x++)if(!(x>>j&1)&&(g[j]>>slot(x,j)&1))
                zero[p[j]]|=1u<<slot(perm[x],p[j]);
            Cube current=zero;array<Cube,64> trans;trans[0]=zero;
            for(unsigned t=0;t<64;t++){
                if(t) {
                    unsigned k=countr_zero(t);current=trans[t&(t-1)];
                    for(int j=0;j<6;j++) if(k!=unsigned(j)) {
                        unsigned bit=1u<<(k-(k>unsigned(j)));
                        unsigned l=(unsigned)mask[countr_zero(bit)];
                        current[j]=((current[j]&l)<<bit)|((current[j]>>bit)&l);
                    }
                    trans[t]=current;
                }
                Key key;key[0]=~current[5];array<int,5> counts;
                for(int j=0;j<5;j++) key[j+1]=counts[j]=20+popcount(current[j]);
                if(!filter.contains(key)||!images.insert(current).second)continue;
                sort(counts.begin(),counts.end());auto& s=results[counts];
                s.total++;auto far=packed(current);
                for(int i=0;i<nr;i++) {
                    int m=matching(lower[i],far,27);s.counts[min(m,27)]++;
                    if(m<s.best){s.best=m;s.first=roots[i];s.second=current;}
                    if(m<=26){if(argc>1)join(i,lower[i],far,current);s.rootIDs.insert(i);s.farIDs.insert(at);}
                }
            }
        }while(next_permutation(p.begin(),p.end()));
    }
    for(auto& [spec,s]:results) {
        for(auto x:spec)cout<<x<<" ";cout<<s.total<<" "<<s.rootIDs.size()<<" "<<s.farIDs.size()<<" "<<s.best<<" ";
        for(int x=0;x<=27;x++)cout<<s.counts[x]<<" ";
        for(auto x:s.first)cout<<x<<" ";for(auto x:s.second)cout<<x<<" ";cout<<"\n";
    }
}
