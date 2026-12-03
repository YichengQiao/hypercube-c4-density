#define main gauge_main
#include "gauge.cpp"
#undef main
struct Modified{Code word;uint16_t flip;uint8_t k;};
using Table=map<Profile,vector<Modified>>;
constexpr int none=448;
int actual(int d,int i){return i|((popcount((unsigned)i)&1)<<6);}
bool addable(const Bank& g,int d,int i){
    int x=actual(d,i),y=x^(1<<d);
    for(int j=0;j<7;j++)if(j!=d&&
        (g[j]&incident[x][j])&&(g[j]&incident[y][j])&&(g[d]&incident[x^(1<<j)][d]))return false;
    return true;
}
Bank rebuild(Orbit& orbit,Modified a){auto g=orbit.graph(a.word,a.k);if(a.flip!=none)g[a.flip>>6]^=U(1)<<(a.flip&63);return g;}
int upper_exact(Bank base,int radius){
    Orbit pool(base,radius);int best=0;for(U x:base)best+=popcount(x);
    pool.allow_dirty=true;auto w=base;pool.generate(w,0,0,0,best,true);
    for(auto s:pool.reps){
        int m=s.n+260;if(m<best)continue;auto g=pool.graph(s.word,s.k);
        Bank required;required.fill(~U(0));bool dirty=false;
        for(auto& f:pool.defects){
            bool full=true;for(int d=0;d<7;d++)if((g[d]&f[d])!=f[d]){full=false;break;}
            if(full){dirty=true;for(int d=0;d<7;d++)required[d]&=f[d];}
        }
        if(dirty){if(any_of(required.begin(),required.end(),[](U x){return x!=0;}))best=max(best,m-1);continue;}
        best=m;
        bool added=false;
        for(int d=0;d<7&&!added;d++){U bits=~g[d];while(bits&&!added){int i=countr_zero(bits);bits&=bits-1;added=addable(g,d,i);}}
        best+=added;
    }
    return best;
}
Table variants(Orbit& orbit,int low,int min_final){
    orbit.allow_dirty=true;
    auto w=orbit.base;orbit.generate(w,0,0,0,low,true);
    Table t;
    for(auto s:orbit.reps){
        int m=s.n+260;auto g=orbit.graph(s.word,s.k);
        Bank required;required.fill(~U(0));bool dirty=false;
        for(auto& f:orbit.defects){
            bool full=true;for(int d=0;d<7;d++)if((g[d]&f[d])!=f[d]){full=false;break;}
            if(full){dirty=true;for(int d=0;d<7;d++)required[d]&=f[d];}
        }
        if(m>=min_final&&!dirty)t[s.p].push_back({s.word,none,s.k});
        for(int d=0;d<7;d++)for(int delta:{-1,1}){
           if(m+delta<min_final||(dirty&&delta>0))continue;
           Profile p=s.p;p[d]+=delta;U bits=delta<0?(g[d]&required[d]):~g[d];
           while(bits){int i=countr_zero(bits);bits&=bits-1;
              if(delta<0||addable(g,d,i))t[p].push_back({s.word,(uint16_t)(64*d+i),s.k});
           }
        }
    }
    return t;
}
struct Row{long long total=0,ties=0;int best=65;Modified a{},b{};int h=-1;};
int main(int argc,char**argv){
    int r=atoi(argv[1]),scan=atoi(argv[2]);int minfinal=argc>3?atoi(argv[3]):297;
    for(int x=0;x<128;x++)for(int d=0;d<7;d++){int e=popcount((unsigned)x)%2?x^(1<<d):x;incident[x][d]=U(1)<<(e&63);}
    Bank a,b;for(U& v:a)cin>>v;for(U& v:b)cin>>v;Orbit A(a,r),B(b,r);
    int lowA=minfinal,lowB=minfinal;
    if(minfinal==0){int ma=upper_exact(a,r),mb=upper_exact(b,r);lowA=598-mb;lowB=598-ma;cout<<"U "<<ma<<' '<<mb<<'\n';}
    Table t=variants(A,lowA-1,lowA),u=variants(B,lowB-1,lowB);
    cout<<"M "<<(A.weights.empty()?0:A.weights.rbegin()->first)<<' '<<(B.weights.empty()?0:B.weights.rbegin()->first)<<'\n';
    for(auto T:{&t,&u}){map<int,long long> count;for(auto& [p,x]:*T){int sum=0;for(int d:p)sum+=d;count[sum]+=x.size();}
      cout<<"V";for(auto [s,n]:count)cout<<' '<<s<<' '<<n;cout<<'\n';}
    map<Profile,long long> sorted_upper;
    for(auto& [q,v]:u){auto key=q;sort(key.begin(),key.end());sorted_upper[key]+=v.size();}
    map<int,long long> placements;
    for(auto& [p,x]:t)for(int h=0;h<7;h++){Profile q;int e=0;for(int d=0;d<7;d++){e+=p[d];q[d]=85+3*(d==h)-p[d];}
       sort(q.begin(),q.end());auto it=sorted_upper.find(q);if(it==sorted_upper.end())continue;
       long long mult=128;int rep=0,last=-1;for(int d:q){rep=d==last?rep+1:1;mult*=rep;last=d;}
       placements[e]+=mult*x.size()*it->second;}
    for(auto [e,c]:placements)cout<<"T "<<e<<' '<<c<<'\n';
    if(argc>4){
       for(auto pair:{make_pair(&A,&t),make_pair(&B,&u)}){
          int threshold=minfinal?298:(pair.first==&A?lowA:lowB);
          long long n=0;for(auto& [p,x]:*pair.second){int sum=0;for(int v:p)sum+=v;if(sum>=threshold)n+=x.size();}
          cout<<"X "<<n<<'\n';for(auto& [p,x]:*pair.second){int sum=0;for(int v:p)sum+=v;if(sum<threshold)continue;
            for(auto s:x){cout<<s.word<<' '<<int(s.k)<<' '<<s.flip;for(auto w:rebuild(*pair.first,s))cout<<' '<<w;cout<<'\n';}}}
    }
    map<pair<int,int>,Row> rows;
    for(auto& [p,x]:t)for(int h=0;h<7;h++){
        Profile q;int sum=0;for(int d=0;d<7;d++){sum+=p[d];q[d]=85+3*(d==h)-p[d];}
        auto ptr=u.find(q);if(ptr==u.end())continue;auto& y=ptr->second;
        if(!scan){rows[{sum,0}].total+=1LL*x.size()*y.size();continue;}
        vector<Bank> pairs;pairs.reserve(y.size());for(auto e:y)pairs.push_back(rebuild(B,e));
        for(auto s:x){auto g=rebuild(A,s);for(size_t j=0;j<y.size();j++){
            auto other=y[j];auto& v=rows[{sum,(s.flip!=none)+(other.flip!=none)}];++v.total;
            int m=matching(g,pairs[j],v.best+1);
            if(m<v.best){v.best=m;v.ties=0;v.a=s;v.b=other;v.h=h;}
            v.ties+=m==v.best;
        }}
    }
    for(auto& [k,v]:rows){cout<<"D "<<k.first<<' '<<k.second<<' '<<v.total<<' '<<v.best<<' '<<v.ties;
       for(auto s:{v.a,v.b})cout<<' '<<s.word<<' '<<int(s.k)<<' '<<s.flip;cout<<' '<<v.h<<'\n';}
}
