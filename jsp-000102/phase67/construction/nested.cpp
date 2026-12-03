// Reorganize both shores at their own internal Q6 cut.
#include "matching.hpp"
#include <fstream>
#include <map>
#include <set>
#include <string>
#include <random>
using W=unsigned char;
using Graph=array<W,128>;
using Small=array<W,64>;
using Shape=array<int,6>;
using Sig=array<array<W,17>,7>;

int insertBit(int x,int d,int value) {
    int lo=(1<<d)-1;
    return (x&lo)|((x&~lo)<<1)|(value<<d);
}
int removeBit(int x,int d) {
    int lo=(1<<d)-1;
    return (x&lo)|((x>>(d+1))<<d);
}
Small slice(const Graph &g,int d,int bit) {
    Small a;
    for(int x=0;x<64;x++) a[x]=removeBit(g[insertBit(x,d,bit)],d);
    return a;
}
template<class T> Bank encode(const T& g){
    Bank a={};int dimension=g.size()==64?6:7;
    for(int x=0;x<(int)g.size();x++) if(!(popcount((unsigned)x)%2))
        for(int i=0;i<dimension;i++) if(g[x]>>i&1) a[i]|=1ULL<<(x&63);
    return a;
}
Shape counts(const Bank &a){Shape c; for(int d=0;d<6;d++)c[d]=popcount(a[d]); return c;}
Shape sorted(Shape c){sort(c.begin(),c.end());return c;}
Sig signature(const Graph &g){
    Sig s={};
    for(int i=0;i<7;i++){
        array<W,8> a={},b={};
        int e=0;
        for(int x=0;x<128;x++) {
            (x>>i&1?b:a)[popcount(g[x])]++;
            e+=(g[x]>>i)&1;
        }
        if(b<a)swap(a,b);
        s[i][0]=e/2;copy(a.begin(),a.end(),s[i].begin()+1);copy(b.begin(),b.end(),s[i].begin()+9);
    }
    sort(s.begin(),s.end());return s;
}
struct Donor {Small g; int index,d,b;Shape q;};
struct Anchor {int group,d,f,c;Small a;Bank bank;Shape want;};
struct Out {Graph g;bool fresh;};
template<int n> array<int,1<<n> labels(const array<int,n>& p){
    array<int,1<<n> v={};for(int x=1;x<1<<n;x++)v[x]=v[x&(x-1)]|(1<<p[countr_zero((unsigned)x)]);return v;
}
Bank translated(Bank a,int t,int dim) {
    for(int j=0;j<6;j++) if(t>>j&1) for(int i=0;i<dim;i++)a[i]=movebit(a[i],j);
    if(popcount((unsigned)t)%2)for(int i=0;i<dim;i++)a[i]=movebit(a[i],i);
    return a;
}
U crossset(const Small& a,const Small& b,const Bank& mat,bool reverse) {
    array<int,64> mate;mate.fill(-1);
    for(int i=0;i<6;i++){
      U m=mat[i];while(m){int x=countr_zero(m),y=x^(1<<i);m&=m-1;mate[x]=y;mate[y]=x;}
    }
    U left=0;vector<int> todo;
    for(int x=0;x<64;x++)if((popcount((unsigned)x)%2)==reverse && mate[x]<0){todo.push_back(x);left|=1ULL<<x;}
    U right=0;
    while(!todo.empty()){
        int x=todo.back();todo.pop_back();
        for(int d=0;d<6;d++) if((a[x]&b[x])>>d&1){
            int y=x^(1<<d);
            if(right>>y&1)continue;
            right|=1ULL<<y;int z=mate[y];assert(z>=0);
            if(!(left>>z&1)){left|=1ULL<<z;todo.push_back(z);}
        }
    }
    U c=left;
    for(int x=0;x<64;x++) if((popcount((unsigned)x)%2)!=reverse && !(right>>x&1))c|=1ULL<<x;
    return c;
}
Graph join(const Small&a,const Small&b,U c,int d,int f) {
    Graph g={};
    for(int x=0;x<64;x++) for(int s=0;s<2;s++)
        g[insertBit(x,d,s^f)]=insertBit((s?b:a)[x],d,c>>x&1);
    return g;
}
string hexword(const Graph& g){
    const char* digits="0123456789abcdef";string s;
    for(int x:g){s+=digits[x>>4];s+=digits[x&15];}return s;
}
int main(int argc,char**argv){
    assert(argc==5);
    array<map<Graph,bool>,4> banks;
    ofstream pairfile(argv[2]),log(argv[3]);
    if(string(argv[1])=="--scan"){
        ifstream bankin(argv[4],ios::binary);Graph g;int h;
        while((h=bankin.get())!=EOF){
            int f=bankin.get();assert(h>=0&&h<4&&(f==0||f==1));
            assert(bankin.read((char*)g.data(),128));assert(banks[h].emplace(g,bool(f)).second);
        }
    }else{
    ifstream fin(argv[1],ios::binary);
    int limit=stoi(argv[4]);vector<Graph> seeds;
    Graph g;while(fin.read((char*)g.data(),128))seeds.push_back(g);
    // The first four are the two ordered anchor pairs. The comparison population follows.
    assert(seeds.size()>14000);set<Sig> old;
    for(auto& w:seeds)old.insert(signature(w));
    vector<Anchor> anchors;map<Shape,vector<Donor>> donors;map<Shape,set<Small>> seen6;
    for(int h=0;h<4;h++)for(int d=0;d<7;d++)for(int side=0;side<2;side++){
       Small a=slice(seeds[h],d,side),b=slice(seeds[h],d,1-side);
       auto want=counts(encode(b)); int c=popcount(encode(seeds[h])[d]);
       anchors.push_back({h,d,side,c,a,encode(a),want});donors[sorted(want)];
    }
    for(int i=0;i<(int)seeds.size();i++)for(int d=0;d<7;d++)for(int f=0;f<2;f++){
       auto a=slice(seeds[i],d,f);auto q=counts(encode(a)),k=sorted(q);
       if(donors.count(k)&&seen6[k].insert(a).second)donors[k].push_back({a,i,d,f,q});
    }
    // Preserve early explicit anchor donors, then sample the other donor words across the full input.
    mt19937 rng(670039);
    for(auto& [_,v]:donors){auto off=find_if(v.begin(),v.end(),[](const Donor& s){return s.index>=4;});shuffle(off,v.end(),rng);}
    for(int h=0;h<4;h++)banks[h][seeds[h]]=false;
    for(auto& h:anchors) {
       auto& avail=donors[sorted(h.want)];int selected=0;long placements=0,good=0;
       for(auto& b:avail){
         if(++selected>limit)break;
         array<int,6> p{0,1,2,3,4,5};
         do{
           bool ok=true;for(int d=0;d<6;d++)if(h.want[p[d]]!=b.q[d])ok=false;if(!ok)continue;
           auto v=labels<6>(p);Small base;
           for(int x=0;x<64;x++)base[v[x]]=v[b.g[x]];
           Bank mapped=encode(base);
           for(int t=0;t<64;t++){
             placements++;auto B=translated(mapped,t,6);int mx=64-h.c;
             auto n=matching(h.bank,B,mx+1);if(n>mx)continue;
             good++;Bank mat;assert(matching(h.bank,B,33,&mat)==n);
             Small right;for(int x=0;x<64;x++)right[x]=base[x^t];
             for(bool rev:{false,true}){
               U c=crossset(h.a,right,mat,rev);assert(popcount(c)==64-n);
               // Sample the two extremal min covers, trimming excess sites in opposite lexicographic orders.
               while(popcount(c)>h.c) {if(rev)c&=c-1;else c^=1ULL<<(63-countl_zero(c));}
               Graph w=join(h.a,right,c,h.d,h.f);
               if(!banks[h.group].count(w))banks[h.group][w]=!old.count(signature(w));
             }
           }
         }while(next_permutation(p.begin(),p.end()));
       }
       log<<"A "<<h.group<<" "<<h.d<<" "<<h.f<<" "<<avail.size()<<" "<<min(limit,(int)avail.size())<<" "<<placements<<" "<<good<<" "<<banks[h.group].size()<<"\n";
    }
    ofstream save(string(argv[2])+".bank",ios::binary);
    for(int h=0;h<4;h++)for(auto& [w,f]:banks[h]){save.put(h);save.put(f);save.write((const char*)w.data(),128);}
    }
    for(int h=0;h<4;h++){
        int hits=0;for(auto& [_,f]:banks[h])hits+=f;
        log<<"P "<<h<<" "<<banks[h].size()<<" "<<hits<<"\n";
    }
    if(getenv("STAGE67_BANKS_ONLY"))return 0;
    for(int pair=0;pair<2;pair++){
        auto& aa=banks[2*pair];auto& bb=banks[2*pair+1];
        array<int,3> best{65,65,65};array<long long,3> work{};
        vector<std::pair<Bank,bool>> left;vector<const Graph*> leftword;
        for(auto& [a,f]:aa){left.emplace_back(encode(a),f);leftword.push_back(&a);}
        // Search every relative isometry consistent with the seven horizontal totals.
        auto fixed=left[0].first;
        for(auto& [b,f]:bb){
          auto raw=encode(b);
          array<int,7> p{0,1,2,3,4,5,6};
          do {
            int heavy=0,light=0;
            for(int d=0;d<7;d++){
               int e=popcount(raw[d])+popcount(fixed[p[d]]);
               heavy+=e==88;light+=e==85;
            }
            if(heavy!=1||light!=6)continue;
            auto label=labels<7>(p);Graph rot;
            for(int x=0;x<128;x++)rot[label[x]]=label[b[x]];
            Bank base=encode(rot);array<Bank,128> maps;for(int t=0;t<128;t++)maps[t]=translated(base,t,7);
            for(int z=0;z<(int)left.size();z++){
                const auto& [ba,g0]=left[z];int k=f+g0;
                for(int t=0;t<128;t++){
                    work[k]++;int n=matching(ba,maps[t],best[k]);
                    if(n>=best[k])continue;
                    best[k]=n;Graph placed;
                    for(int x=0;x<128;x++)placed[x]=rot[x^t];
                    pairfile<<pair<<" "<<k<<" "<<n<<" "<<t<<" "<<hexword(*leftword[z])<<" "<<hexword(placed)<<"\n";
                }
            }
          }while(next_permutation(p.begin(),p.end()));
        }
        for(int k=0;k<3;k++)log<<"C "<<pair<<" "<<k<<" "<<work[k]<<" "<<best[k]<<"\n";
    }
}
