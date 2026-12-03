// Organize all charts by ordered quota before comparing any edges.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main omitted_main
#include "../deg/extend.cpp"
#undef main
#pragma GCC diagnostic pop
using Bits=__uint128_t;
using Field=array<Bits,7>;
int weight(Bits m){return __builtin_popcountll(m)+__builtin_popcountll(m>>64);}
int low(Bits m){return uint64_t(m)?__builtin_ctzll(m):64+__builtin_ctzll(m>>64);}
int direction(int a,int b){return __builtin_ctz(a^b);}
void insert(Field &g,int a,int b){g[direction(a,b)]|=Bits(1)<<min(a,b);}
using Inventory=map<S,vector<Field>>;
Inventory near(int z){
    Inventory out;
    for(int ix=0;ix<74;ix++){
        array<pair<int,int>,300> edges;array<int,7> cnt{};
        for(auto &[x,y]:edges){cin>>x>>y;cnt[direction(x,y)]++;}
        assert(cnt[6]==52);
        array<int,6> p={0,1,2,3,4,5};
        do{
            if(cnt[p[5]]!=z)continue;
            S order;for(int i=0;i<5;i++)order[i]=cnt[p[i]];
            if(!is_sorted(order.begin(),order.end()))continue;
            int a[128];for(int k=0;k<128;k++){a[k]=k&64;for(int j=0;j<6;j++)a[k]|=((k>>p[j])&1)<<j;}
            for(int tr=0;tr<128;tr++){
                Field q{};for(auto [x,y]:edges)insert(q,tr^a[x],tr^a[y]);
                out[order].push_back(q);
            }
        }while(next_permutation(p.begin(),p.end()));
    }
    for(auto &[q,b]:out){sort(b.begin(),b.end());b.erase(unique(b.begin(),b.end()),b.end());}
    return out;
}
int loss[113];
using Option=pair<G,uint32_t>;
int count(Field const&g,int z){
    int s=0;for(int d=0;d<5;d++)s+=__builtin_popcount(g[d]>>(32+z*64));return s;
}
Field far(G x,G y,uint32_t w,Option a,Option b,const S& req){
    S p={0,1,2,3,4};sort(p.begin(),p.end(),[&](int i,int j){return pair(req[i],i)<pair(req[j],j);});
    int pi[128];for(int i=0;i<128;i++){
        pi[i]=i&96;for(int j=0;j<5;j++)pi[i]|=((i>>p[j])&1)<<j;
    }
    Field f{};
    for(auto [off,d]:{pair(0,x),pair(64,y),pair(32,a.first),pair(96,b.first)})
        for(int i=0;i<5;++i)for(unsigned u=d[i];u;u&=u-1){
            int x=off+add(__builtin_ctz(u),i);insert(f,pi[x],pi[x+(1<<i)]);
        }
    for(int i=0;i<32;i++){
        if((w>>i)&1)insert(f,pi[i],pi[i+64]);
        if((a.second>>i)&1)insert(f,pi[i],pi[i+32]);
        if((b.second>>i)&1)insert(f,pi[i+64],pi[i+96]);
    }
    return f;
}
int contradict(Field const&g,Field const&f,int goal){
    Bits used=0,b;
    #define STEP(i) b=(g[i]&f[i])&~(used|(used>>(1<<i)));used|=b|(b<<(1<<i))
    STEP(0);STEP(1);STEP(2);STEP(3);STEP(4);STEP(5);STEP(6);
    if(weight(used)>=2*goal)return 0;
    used=0;
    STEP(5);STEP(4);STEP(3);STEP(2);STEP(1);STEP(0);STEP(6);
    if(weight(used)>=2*goal)return 1;
    used=0;
    STEP(6);STEP(5);STEP(1);STEP(3);STEP(0);STEP(2);STEP(4);
    if(weight(used)>=2*goal)return 2;
    array<int,7> order={0,1,2,3,4,5,6};
    do{
        used=0;
        for(int d:order){STEP(d);}
        if(weight(used)>=2*goal)return 3;
    }while(next_permutation(order.begin(),order.end()));
    return 4;
}
int main(int argc,char **argv){
 int C=atoi(argv[1]),z=atoi(argv[2]),D=177+z-C;bool tally=argc>=4;
 Inventory db=near(z);
 set<S> dense;
 for(int i=0;i<557;++i){S q;for(int&x:q)cin>>x;sort(q.begin(),q.end());dense.insert(q);}
 init();
 int cap[]={80,85,90,95,100,101,104,107,108,109,110,111,112};
 for(int i=0;i<=112;i++)loss[i]=lower_bound(cap,cap+13,i)-cap;
 for(auto &[key,b]:db){
     cout<<"near";for(auto k:key)cout<<" "<<k;cout<<" "<<b.size()<<endl;
 }
 long total[2]={},pairs[2]={},buckets[2][5]={};
 for(auto &[t,id,j,x,y,w]:roots)if(t==25+C){
    S base=spec(x)+spec(y);
    for(auto &[key,pool]:db){
        S q=key;
        do{
            S quota;for(int i=0;i<5;i++)quota[i]=85-q[i]-base[i];
            for(int s=0;s<2;s++)
                for(auto &[e,d,u]:extend(s?y:x)){
                    if(e!=132||n(d)<D-56)continue;
                    S rest=spec(d);for(int i=0;i<5;i++)rest[i]=quota[i]-rest[i];
                    int missing=D-n(d);sort(rest.begin(),rest.end());
                    if(missing>=55&&!dense.contains(rest))continue;
                    if(missing==54&&(rest[0]<6||rest[4]>16||rest[0]+rest[1]<18||rest[3]+rest[4]>24))continue;
                    total[0]++;pairs[0]+=pool.size();if(tally)continue;
                    Option a={d,u},b={};if(s)swap(a,b);
                    auto f=far(x,y,w,a,b,q);
                    for(const auto &g:pool){
                        int debt=loss[count(g,1-s)+missing];
                        buckets[0][contradict(g,f,44-debt)]++;
                    }
                }
        }while(next_permutation(q.begin(),q.end()));
    }
    for(auto &[t0,d0,j0]:extend(x))if(t0==131&&n(d0)>=D-56)
        for(auto &[t1,d1,j1]:extend(y))if(t1==131&&n(d0)+n(d1)==D){
            S q=spec(d0)+spec(d1)+base;for(auto&i:q)i=85-i;
            S key=q;sort(key.begin(),key.end());
            if(!db.count(key))continue;
            auto&pool=db.at(key);total[1]++;pairs[1]+=pool.size();if(tally)continue;
            auto f=far(x,y,w,{d0,j0},{d1,j1},q);
            for(const auto&g:pool)buckets[1][contradict(g,f,44)]++;
        }
 }
 for(int i=0;i<2;i++){
    cout<<"families "<<total[i]<<" placements "<<pairs[i]<<" buckets";
    for(auto x:buckets[i])cout<<" "<<x;cout<<endl;
 }
}

