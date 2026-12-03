// A second physical canonical labelling, independent of the census code.
#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
using L=uint64_t;
using G=array<U,6>;
static int stride(int i,int x){
    return (x&((1<<i)-1))+(x>>(i+1)<<i);
}
static U on(G const &g,int i,int x){return g[i]>>stride(i,x)&1;}
static int edges(G const&g){int z=0;for(U a:g)z+=popcount(a);return z;}
static G part(G const&g,int n,int i,int b){
    G h{};
    for(int x=0;x<1<<n;x++)if((x>>i&1)==b)for(int j=0;j<n;j++)
        if(i!=j&&!(x>>j&1)&&on(g,j,x)){
            int k=j-(j>i);h[k]|=1u<<stride(k,stride(i,x));
        }
    return h;
}
static void legal(G const &g,int n){
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int x=0;x<1<<n;x++)
        if(!(x>>i&1)&&!(x>>j&1)&&on(g,i,x)&&on(g,j,x)&&on(g,j,x+(1<<i)))
            assert(!on(g,i,x+(1<<j)));
}
L hash1(L a){
    a=(a^(a>>29))*0x3c79ac492ba7b653ULL;
    a=(a^(a>>33))*0x1c69b3f74ac4ae35ULL;
    return a^(a>>27);
}
struct Hash{size_t operator()(G const&g)const{
    L z=0;for(U a:g)z=hash1(z+a);return z;
}};
struct Canon{G word;int aut;};
template<int n> Canon classify(G const &g){
    constexpr int V=1<<n;
    // Colour each vertex by its incident directions' global counts and presence.
    // Refine once along edges. Ties are *always* resolved by full physical labelling.
    L h[V]={},f[V]={},colour[n][2];
    for(int i=0;i<n;i++){
        for(int s=0;s<2;s++)colour[i][s]=hash1(2*popcount(g[i])+s+3);
        for(int x=0;x<V;x++)h[x]+=colour[i][on(g,i,x)];
    }
    for(int i=0;i<n;i++)for(int x=0;x<V;x++)
        f[x]+=hash1(h[x^(1<<i)]^colour[i][on(g,i,x)]);
    L maxc=*max_element(f,f+V);
    Canon best{};best.aut=0;
    for(int x=0;x<V;x++)if(f[x]==maxc){
        L key[n];
        for(int i=0;i<n;i++)key[i]=hash1(f[x^(1<<i)]^colour[i][on(g,i,x)]);
        int p[n];iota(p,p+n,0);
        sort(p,p+n,[&](int a,int b){return key[a]<key[b]||(key[a]==key[b]&&a<b);});
        int start[n],b=0;
        for(int j=0;j<n;j++){
            if(j&&key[p[j]]!=key[p[j-1]])b=j;
            start[j]=b;
        }
        for(;;){
            int points[V];points[0]=x;
            for(int j=0;j<n;j++)for(int v=0;v<1<<j;v++)
                points[v+(1<<j)]=points[v]^(1<<p[j]);
            G w{};
            for(int j=0;j<n;j++)for(int t=0;t<V/2;t++){
                int a=(t&((1<<j)-1))+(t>>j<<(j+1));
                w[j]|=on(g,p[j],points[a])<<t;
            }
            if(!best.aut||w>best.word)best={w,1};
            else if(w==best.word)best.aut++;
            int j=n-1;
            while(j>=0&&!next_permutation(p+start[j],p+j+1))j=start[j]-1;
            if(j<0)break;
        }
    }
    return best;
}
unordered_map<G,int,Hash> five;
unordered_set<G,Hash> roots;
unordered_map<G,int,Hash> cache4;
int lowerMass(G const&g){
    int s=edges(g);
    if(s>=55){auto c=classify<5>(g);assert(five.at(c.word)==c.aut);return c.aut;}
    assert(s==54);
    int low=16,r=0;
    for(int i=0;i<5;i++)low=min(low,popcount(g[i]));
    for(int i=0;i<5;i++)if(popcount(g[i])==low)
        for(int b=0;b<2;b++){
            G a=part(g,5,i,b);
            if(2*edges(a)>54-low)continue;
            assert(edges(a)>=20&&54-low-edges(a)>=22);
            auto [u,fresh]=cache4.try_emplace(a);
            if(fresh)u->second=classify<4>(a).aut;
            r+=u->second;
        }
    return r;
}
U word4(G const&g){U v=0;for(int i=0;i<4;i++)v|=g[i]<<(8*i);return v;}
unordered_set<U> mins;
void checkRoot(G const &a){
    if(edges(a)>54){assert(roots.count(a));return;}
    assert(edges(a)==54);
    int cross=popcount(a[4]);
    for(int i=0;i<4;i++)assert(popcount(a[i])>=cross);
    G r=part(a,5,4,0);assert(2*edges(r)<=54-cross);
    U w=word4(r);
    if(!mins.insert(w).second)return;
    int p[4]={0,1,2,3};
    do for(int flip=0;flip<16;flip++){
        U z=0;
        for(int x=0;x<16;x++){
            int y=flip;for(int d=0;d<4;d++)y^=(x>>d&1)<<p[d];
            for(int d=0;d<4;d++)if(!(x>>d&1)&&on(r,d,x))
                z|=1u<<(8*p[d]+stride(p[d],y));
        }
        assert(w<=z);
    }while(next_permutation(p,p+4));
}
G unpack(L a,L b){assert(b<65536);G g{};
    for(int i=0;i<4;i++)g[i]=a>>(16*i)&65535;g[4]=b;return g;}
int main(int ac,char **av){
    assert(ac==5);
    int t=atoi(av[1]);
    ifstream bank(av[2]),packed(av[3],ios::binary),raw(av[4]);
    int k,s;L a,b,c,d;U j;
    while(bank>>k>>a>>b>>s){
        G g=unpack(a,b);legal(g,5);assert(edges(g)==k);
        auto cls=classify<5>(g);assert(cls.aut*s==3840);
        assert(five.emplace(cls.word,cls.aut).second&&roots.insert(g).second);
    }
    assert(five.size()==557);
    unordered_map<G,int,Hash> left;
    L mass=0,count=0,labelled=0;map<int,int>stab;
    U z[8];
    while(packed.read((char*)z,sizeof(z))){
        G g;copy_n(z,6,g.begin());assert(edges(g)==130);legal(g,6);
        int m=0;
        for(int i=0;i<6;i++){
            assert(popcount(g[i])>=t);
            if(popcount(g[i])!=t)continue;
            for(int s=0;s<2;s++){
                G l=part(g,6,i,s);
                int n=edges(l);assert(n>=54&&n<=56);
                if(2*n<=130-t)m+=lowerMass(l);
            }
        }
        auto cls=classify<6>(g);
        assert(cls.aut*z[6]==46080&&m>0&&m==cls.aut*z[7]);
        assert(left.emplace(cls.word,z[7]).second);
        mass+=m;count+=z[7];labelled+=z[6];stab[cls.aut]++;
    }
    assert(!packed.gcount());
    unordered_set<G,Hash> seen;seen.reserve(count);
    unordered_set<G,Hash> done;
    while(raw>>a>>b>>c>>d>>j){
        G lo=unpack(a,b),hi=unpack(c,d),g{};
        assert(edges(lo)<=edges(hi)&&popcount(j)==t);
        if(done.insert(lo).second)checkRoot(lo);
        for(int i=0;i<5;i++)g[i]=lo[i]|(hi[i]<<16);g[5]=j;
        assert(seen.insert(g).second);
        auto ident=classify<6>(g);
        assert(left.at(ident.word)-->0);
    }
    assert(seen.size()==count);
    for(auto &v:left)assert(!v.second);
    cout<<t<<" "<<left.size()<<" "<<count<<" "<<labelled<<" "<<mass<<" "<<done.size()<<"\n";
    for(auto [m,v]:stab)cout<<m<<" "<<v<<"\n";
}
