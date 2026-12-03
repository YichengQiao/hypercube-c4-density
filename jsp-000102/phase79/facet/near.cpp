// All 64 vertices, parity-left at address j with an appended parity bit.
struct Task{G m;int lo,hi,id,cap;};
struct Data{vector<G>b;};
#include "gpu.hpp"
G packBits(G v){
 G out{};
 for(U j=0;j<32;j++){
    int x=j|((popcount(j)&1)<<5);
    for(int d=0;d<6;d++)if(v[d]>>slot(x,d)&1)out[d]|=1u<<j;
 }
 return out;
}
int main(int argc,char**argv){
 assert(argc==6);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 Q goal;for(auto&v:goal)cin>>v; int k=atoi(argv[1]),bs=atoi(argv[4]);
 map<Q,vector<G>>ls,all;map<Q,vector<pair<int,int>>>tasks;
 ifstream low(argv[3],ios::binary); G g;
 while(low.read((char*)&g,24)){
    assert(popcount(g[5])==32-k);
    ls[count(g)].push_back(g);
    if(bs>6){U m,n;low.read((char*)&m,4);if(bs>7)low.read((char*)&n,4);assert(low);}
 }
 assert(low.eof()&&low.gcount()==0);
 auto good=[&](Q p,Q s){for(int a=0;a<5;a++)p[a]+=s[a];sort(p.begin(),p.end());return p==goal;};
 auto accept=[&](Q s){for(auto &l:ls)if(good(s,l.first))return true;return false;};
 int n;cin>>n;
 while(n--){
    for(auto&v:g)cin>>v;
    array<int,6>p{0,1,2,3,4,5};map<Q,vector<G>>seen;
    do{
       if(popcount(g[find(p.begin(),p.end(),5)-p.begin()])!=19+k)continue;
       Q q=count(Move(p,0).apply(g));if(!accept(q))continue;
       auto &v=seen[q];for(int t=0;t<64;t++)v.push_back(Move(p,t).apply(g));
    }while(next_permutation(p.begin(),p.end()));
    for(auto&[q,v]:seen){
       sort(v.begin(),v.end());all[q].insert(all[q].end(),v.begin(),unique(v.begin(),v.end()));
    }
 }
 assert(cin);
 Data db;vector<G>raw;
 for(auto&[q,v]:all){
    int base=raw.size();raw.insert(raw.end(),v.begin(),v.end());
    for(G x:v)db.b.push_back(packBits(x));
    for(auto &l:ls)if(good(q,l.first))tasks[l.first].push_back({base,raw.size()});
 }
 all.clear();
 Filter gpu(db,argv[2]);
 long sum=0,pass=0,parents=0,solutions=0,weak=0;
 double busy=0;
 using Item=pair<int,int>;
 for(auto&[q,v]:ls){
    vector<Task>a;vector<Item> pairs;
    auto flush=[&](){
        if(a.empty())return;
        auto st=chrono::steady_clock::now();
        gpu.pass(a,[&](U t,U j){pairs.emplace_back(a[t].id,j);});
        busy+=chrono::duration<double>(chrono::steady_clock::now()-st).count();
        pass+=pairs.size();
        vector<Item>res;
        auto test=[&](int i,int j){
           G both;for(int b=0;b<6;b++)both[b]=v[i][b]&raw[j][b];
           A x=graph(both);
           Match m(x,26);if(m.n>26)return;
           res.emplace_back(i,j);
        };
        for(auto[i,j]:pairs)test(i,j);
        sort(res.begin(),res.end());
        if(atoi(argv[5])){
           auto prev=std::move(res);res.clear();
           for(auto t:a)for(int j=t.lo;j<t.hi;j++)test(t.id,j);
           sort(res.begin(),res.end());assert(prev==res);
        }
        for(auto [i,j]:res){
           G both;for(int b=0;b<6;b++)both[b]=v[i][b]&raw[j][b];
           A x=graph(both);Match m(x,26);assert(m.n>=25&&m.n<=26);parents++;
           if(m.n!=26){weak++;print(cout,v[i],raw[j],0);continue;}
           for(auto z:maximum(x,m)){solutions++;print(cout,v[i],raw[j],z);}
        }
        pairs.clear();a.clear();
    };
    long start=sum;
    for(int i=0;i<(int)v.size();i++){
       auto m=packBits(v[i]);for(auto[lo,hi]:tasks[q]){
          a.push_back({m,lo,hi,i,26});sum+=hi-lo;
       }
       if(sum-start>90000000){flush();start=sum;}
    }
    flush();
 }
 cerr<<k<<" "<<sum<<" "<<pass<<" "<<parents<<" "<<solutions<<" "<<weak<<" "<<busy<<"\n";
}
