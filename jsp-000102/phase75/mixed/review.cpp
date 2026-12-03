set<G> audit(G g,int u,int v,int x){
    int centers[]={x,x|(1<<u),x|(1<<v),x|(1<<u)|(1<<v)};
    int idx[128][7]={};U stars[4]={},z=0,orig=0;vector<int>keys;
    for(int i=0;i<4;i++)for(int d=0;d<7;d++){
        int a=centers[i],b=a^(1<<d);
        if(!idx[a][d]){
           U bit=1u<<z++;idx[a][d]=idx[b][d]=bit;
           int k=0,j=0;
           for(int p=0;p<7;p++)if(p!=d)k|=((a>>p)&1)<<j++;
           keys.push_back(64*d+k);if(!(g[d]>>k&1))orig|=bit;
        }
        stars[i]|=idx[a][d];
    }
    assert(z==24);
    auto lookup=[&](int y,int d){
        if(idx[y][d])return U(idx[y][d]);
        int k=0,j=0;for(int p=0;p<7;p++)if(p!=d)k|=((y>>p)&1)<<j++;
        return (g[d]>>k&1)?0u:1u<<24;
    };
    set<U>clauses;
    for(auto y:centers)for(int i=0;i<7;i++)for(int j=0;j<i;j++){
        U m=lookup(y,i)|lookup(y,j)|lookup(y^(1<<i),j)|lookup(y^(1<<j),i);
        if(m>>24)continue;
        assert(m&orig);clauses.insert(m);
    }
    vector<U>s(clauses.begin(),clauses.end());assert(s.size()<=64);
    sort(s.begin(),s.end(),[](U a,U b){return popcount(a)<popcount(b);});
    W covered[24]={};
    for(U i=0;i<s.size();i++)for(U t=s[i];t;t&=t-1)covered[countr_zero(t)]|=1ull<<i;
    W full=(1ull<<s.size())-1;
    auto hit=[&](U z){W a=0;for(;z;z&=z-1)a|=covered[countr_zero(z)];return a;};
    U groups[16]={};for(U i=1;i<16;i++)groups[i]=groups[i&(i-1)]|stars[countr_zero(i)];
    set<G>got{g};
    auto better=[&](auto &&self,W need,U star,int rem)->bool{
        if(!need)return true;
        if(!rem)return false;
        U opts=s[countr_zero(need)]&star;
        for(;opts;opts&=opts-1)if(self(self,need&~covered[countr_zero(opts)],star,rem-1))return true;
        return false;
    };
    auto walk=[&](auto &&self,U h,U ban,W miss,int limit)->void{
        if(!miss){
            int loss=popcount(h)-popcount(orig);
            for(U kk=1;kk<16;kk++)if(popcount(kk)<=loss&&!(h&~orig&~groups[kk]))return;
            for(U a:stars)if(U del=h&a){
                W missing=full&~hit(h^del);
                if(better(better,missing,a,popcount(del)-1))return;
            }
            G m=g;
            for(U t=h^orig;t;t&=t-1){
                int a=keys[countr_zero(t)];m[a/64]^=1ull<<(a%64);
            }
            got.insert(m);return;
        }
        if(!limit)return;
        U options=s[countr_zero(miss)]&~ban;
        while(options){
           int i=countr_zero(options);U t=1u<<i;
           self(self,h|t,ban,miss&~covered[i],limit-1);
           ban|=t;options^=t;
        }
    };
    walk(walk,0,0,full,popcount(orig)+3);
    return got;
}
int main(int ac,char**av){
    U f=atoi(av[1]);U i=0,b=0,variants_checked=0;
    G g;
    while(cin>>g[0]){
        for(int j=1;j<7;j++)cin>>g[j];
        for(int a=0;a<7;a++)for(int c=0;c<a;c++)for(int x=0;x<128;x++)if(!((x>>a|x>>c)&1)){
            if(i++%f)continue;
            auto alt=audit(g,a,c,x);
            auto raw=variants(g,c,a,x);
            assert(alt==set<G>(raw.begin(),raw.end()));
            variants_checked+=alt.size();b++;
        }
    }
    cout<<i<<" "<<b<<" "<<variants_checked<<endl;
}
