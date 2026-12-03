bool bit(G g,int i,int x){return g[i]>>slot(x,i)&1;}
vector<pair<int,int>> candidates(G g,int last=5){
    vector<pair<int,int>>v;
    for(int i=0;i<last;i++)for(unsigned k=~g[i];k;k&=k-1){
        int x=vertex(countr_zero(k),i),y=x^(1<<i);bool yes=true;
        for(int d=0;d<6;d++)if(d!=i&&bit(g,d,x)&&bit(g,d,y)&&bit(g,i,x^(1<<d)))yes=false;
        if(yes)v.emplace_back(i,x);
    }
    return v;
}
int main(int argc,char**argv){
 assert(argc==3);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 array<int,6>p{0,1,2,3,4,5};vector<Move>actions;
 do{for(int t=0;t<64;t++)actions.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()-1));
 Seeds a,b;a.get(26,actions);b.get(25,actions);
 vector<vector<pair<int,int>>> cand;
 for(G g:a.data)assert(candidates(g).empty());
 for(G g:b.data)cand.push_back(candidates(g));
 map<int,int>high;for(auto&c:cand)high[c.size()]++;
 for(auto [k,n]:high)cerr<<k<<" "<<n<<"\n";
 string base=argv[2];ifstream pairs(argv[1],ios::binary);assert(pairs);
 ofstream keep(base+"-exact"),cores(base+"-core"),full(base+"-all"),pairids(base+"-pairs",ios::binary);
 map<Q,array<long,8>>stats;Row pair;
 while(pairs.read((char*)&pair,8)){
    auto[i,j,k,n]=pair;assert(n==26||n==27);
    G x=actions[k].apply(a.data[i]),y=b.data[j];
    Q q;for(int d=0;d<5;d++)q[d]=popcount(x[d])+popcount(y[d]);
    sort(q.begin(),q.end());auto &s=stats[q];s[0]++;
    exact.clear();maximal.clear();check(graph(x),graph(y),n);assert(!exact.empty());
    s[1]+=exact.size();W require=0;bool viable=true;
    for(auto [d,u]:cand[j]){
       int v=u^(1<<d);
       require|=1ull<<u|1ull<<v;
       if(!bit(x,d,u))viable=false;
    }
    W maybe=0;for(W z:exact){maybe|=z;print(full,x,y,z);}
    if(!viable)continue;s[2]++;
    if((maybe&require)!=require)continue;s[3]++;
    W core=~0ull;unsigned chosen=0;
    for(W z:exact)if((z&require)==require){core&=z;print(keep,x,y,z);chosen++;}
    if(chosen){
        print(cores,x,y,core);s[4]++;s[5]+=chosen;
        if(!require)s[6]++,s[7]+=chosen;
        pairids.write((char*)&pair,8);
    }
 }
 assert(pairs.eof()&&keep&&cores&&full&&pairids);
 for(auto [q,r]:stats){for(int v:q)cout<<v<<" ";for(long x:r)cout<<x<<" ";cout<<"\n";}
}
