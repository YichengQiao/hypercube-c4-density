#include <bitset>
struct Trial { int width=999, merit=-1; vector<int> order; map<int,set<int>> near; };
Trial choose_plan(const vector<Factor>& faces,const map<int,set<int>>& marks,const set<int>& V,int cap,int design){
    using B=bitset<256>;
    Trial best;
    bool rich=atoi(getenv("TWEAK"))==-2;
    for(int style=0;style<=(design?4:0);style++) for(int threshold:{4,5,6,7,8,9}){
        if(!rich&&threshold==8)continue;
        array<B,256> g{};array<B,256> extended;
        auto clique=[&](const B& c){for(size_t i=c._Find_first();i<256;i=c._Find_next(i)){g[i]|=c;g[i].reset(i);}};
        for(const auto& f:faces){B c;for(int i:f.var)c.set(i);clique(c);}
        for(int x:V){
            B a;for(int y:marks.at(x))a.set(y);
            if(style==1 && a.count()<5)a.reset();
            if(style==2 && a.count()<6)a.reset();
            if((style==3 && popcount(unsigned(x))%2==0)||(style==4 && popcount(unsigned(x))%2==1))a.reset();
            int in=0;for(int i=0;i<8;i++)in+=V.contains(x^(1<<i));
            if(rich?((style==0||a.count()>0)&&in>=threshold):(a.count()>=size_t(threshold)))for(int i=0;i<8;i++){int y=x^(1<<i);if(V.contains(y))a.set(y);}
            extended[x]=a;
            if(a.count()>=4){a.set(x);clique(a);}
        }
        B alive;for(int v:V)alive.set(v);
        int width=0;
        vector<B> bag;vector<int> order;
        while(alive.any()){
            int win=-1,bestfill=INT_MAX,bestdeg=INT_MAX;
            for(size_t i=alive._Find_first();i<256;i=alive._Find_next(i)){
                auto set=g[i];int d=set.count();
                if(d>cap)continue;
                int fill=0;for(size_t u=set._Find_first();u<256;u=set._Find_next(u))fill+=(set&~g[u]).count();
                if(fill<bestfill || (fill==bestfill&&d<bestdeg)){win=i;bestfill=fill;bestdeg=d;}
            }
            if(win==-1){width=cap+1;break;}
            order.push_back(win);width=max(width,bestdeg);
            B c=g[win];c.set(win);bag.push_back(c);clique(g[win]);
            for(size_t u=g[win]._Find_first();u<256;u=g[win]._Find_next(u))g[u].reset(win);
            alive.reset(win);
        }
        if(width>cap)continue;
        map<int,set<int>> chosen;int merit=0;
        for(int x:V){
            B a=extended[x],all;for(int i=0;i<8;i++)if(V.contains(x^(1<<i)))all.set(x^(1<<i));
            size_t hits=a.count();B winner=a;
            for(auto c:bag)if(c.test(x)&&(design||(a&~c).none())){
                B more=c&all;if(more.count()>hits){hits=more.count();winner=more;}}
            for(size_t j=winner._Find_first();j<256;j=winner._Find_next(j))chosen[x].insert(j);
            if(hits>=4)merit+=hits*(hits-1)*(hits-2)*(hits-3)/24;
        }
        if(merit>best.merit){best={width,merit,order,chosen};}
    }
    return best;
}
