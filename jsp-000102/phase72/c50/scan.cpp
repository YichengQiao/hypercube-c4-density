// A projected row retains an actual unordered pair of five-dimensional hole masks
// in a common coordinate frame, as well as all six directional quotas in that frame.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <immintrin.h>
#include <numeric>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using W=uint64_t;using M=uint32_t;using E=std::array<int,6>;
int table[5][65536];
std::vector<W> cells[64];
std::unordered_set<M> high[2];
std::array<std::array<unsigned,32>,5> gen;
std::vector<M> orbit(M word){
    std::vector<M> q{word};std::unordered_set<M> used{word};
    for(size_t at=0;at<q.size();at++)for(auto &g:gen){
        M r=0;for(M s=q[at];s;s&=s-1)r|=M(1)<<g[std::countr_zero(s)];
        if(used.insert(r).second)q.push_back(r);
    }
    return q;
}
const int ordinary[]={80,85,90,95,100,101,104,107,108,109,110,111,112,112,112};
int semicap(M mask){
    int k=std::popcount(mask),bound=ordinary[k];
    if((k==7||k==8||k==9)&&!high[1].contains(mask)){
        bound=std::min(bound,(high[0].contains(mask)?99:98)+k);
    }
    return bound;
}
int fourCost(M H){
    int s=0;
    for(int i=0;i<5;i++){
        const auto& c=cells[31^(1<<i)];
        s+=table[4][_pext_u32(H,M(c[0]))]+table[4][_pext_u32(H,M(c[1]))];
    }
    return s/4;
}
struct Half{M h;int p;};
struct Pattern{int index;E d;std::array<int,64> required;};
int main(int argc,char**argv){
    int goal=atoi(argv[1]);bool counts=argc>2;
    for(int k=1;k<=4;k++)for(int m=0;m<(1<<(1<<k));m++)
        if(scanf("%d",&table[k][m])!=1)return 2;
    for(int i=0;i<5;i++)for(int x=0;x<32;x++)
        gen[i][x]=i==4?(x^1):((((x>>i)^(x>>(i+1)))&1)?x^(3<<i):x);
    for(int i=0;i<2;i++){
        int n;if(scanf("%d",&n)!=1)return 2;
        for(int t=0;t<n;t++){unsigned m;if(scanf("%u",&m)!=1)return 2;
            for(M s:orbit(m))high[i].insert(s);}
    }
    std::vector<int> four,small;
    for(int axes=1;axes<64;axes++){
        int k=std::popcount(unsigned(axes));if(k>5)continue;
        for(int base=0;base<64;base++)if(!(base&axes)){
            W s=0;for(int x=0;x<64;x++)if((x&~axes)==base)s|=W(1)<<x;
            cells[axes].push_back(s);
        }
        if(k==4)four.push_back(axes);
        if(k<4)small.push_back(axes);
    }
    int n;if(scanf("%d",&n)!=1||!n)return 2;
    std::vector<Pattern> patterns;
    int C=-1;
    for(int index=0;index<n;index++){
        E v{};for(int &x:v)if(scanf("%d",&x)!=1)return 2;
        int q=goal-v.front();if(C!=-1&&q!=C)return 3;C=q;
        std::rotate(v.begin(),v.begin()+1,v.end());
        do{
            Pattern p{};p.d=v;p.index=index;
            for(int m=0;m<64;m++)for(int i=0;i<6;i++)if(m>>i&1)p.required[m]+=v[i];
            patterns.push_back(p);
        }while(std::next_permutation(v.begin(),v.begin()+5));
    }
    std::vector<Half> halves[10];
    for(int k=6;k<=8;k++){
        if(ordinary[k]+ordinary[14-k]<C)continue;
        W mask=(W(1)<<k)-1;
        while(mask<W(1)<<32){
            if(fourCost(M(mask))+ordinary[14-k]>=C){
                int p=std::min(fourCost(M(mask)),semicap(M(mask)));
                if(p+ordinary[14-k]>=C)halves[k].push_back({M(mask),p});
            }
            W low=mask&-mask,x=mask+low;mask=x+(((x^mask)/low)>>2);
        }
        std::sort(halves[k].begin(),halves[k].end(),[](auto&a,auto&b){return a.p>b.p;});
    }
    std::array<int,64> minrequired;
    for(int m=0;m<64;m++){
        minrequired[m]=10000;
        for(auto &p:patterns)minrequired[m]=std::min(minrequired[m],p.required[m]);
    }
    W total=0,passingFour=0,passingFive=0;
    for(int k=6;k<=7;k++){
        std::unordered_set<M> done;size_t reps=0;W placements=0;
        for(auto &lo:halves[k]){
            if((k==7 && 2*lo.p<C) || done.contains(lo.h))continue;
            auto group=orbit(lo.h);done.insert(group.begin(),group.end());
            M lower=*std::min_element(group.begin(),group.end());reps++;
            for(auto &hi:halves[14-k]){
                if(lo.p+hi.p<C)break;
                placements++;if(counts)continue;
                W H=lower|(W(hi.h)<<32);std::array<int,64> cap{};
                int weight=0;
                for(int m:four){
                    int s=0;for(W c:cells[m])s+=table[4][_pext_u64(H,c)];
                    if(s<minrequired[m])goto prune;
                    cap[m]=s;weight+=s;
                }
                if(weight<goal*10)goto prune;
                passingFour++;
                weight=0;
                for(int i=0;i<6;i++){
                    int m=63^(1<<i),s=0;
                    for(W w:cells[m]){
                        M sub=_pext_u64(H,w);
                        s+=std::min(semicap(sub),fourCost(sub));
                    }
                    if(s<minrequired[m])goto prune;
                    cap[m]=s;weight+=s;
                }
                if(weight<goal*5)goto prune;
                passingFive++;
                for(int m:small){
                    int s=0,d=std::popcount(unsigned(m));
                    for(W c:cells[m])s+=table[d][_pext_u64(H,c)];
                    if(s<minrequired[m])goto prune;cap[m]=s;
                }
                for(auto &p:patterns){
                    bool ok=true;for(int m=1;m<63;m++)if(cap[m]<p.required[m]){ok=false;break;}
                    if(ok){printf("%d %llu",p.index,(unsigned long long)H);for(int a:p.d)printf(" %d",a);putchar('\n');}
                }
                prune:;
            }
        }
        total+=placements;
        fprintf(stderr,"%d %zu %zu %zu %llu\n",k,halves[k].size(),reps,halves[14-k].size(),(unsigned long long)placements);
    }
    fprintf(stderr,"0 %zu %llu %llu %llu\n",patterns.size(),(unsigned long long)total,(unsigned long long)passingFour,(unsigned long long)passingFive);
}


