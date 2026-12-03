void print(ostream&f,G a,G b,W z){
    W h=unsigned(~a[5])|(W(unsigned(~b[5]))<<32);
    f<<h;
    for(int s=0;s<2;s++){
       for(int j=0;j<5;j++)f<<" "<<((a[j]>>(16*s)&65535u)|((b[j]>>(16*s))<<16));
       f<<" "<<unsigned(z>>(32*s));
    }
    for(int j=0;j<5;j++)f<<" "<<(popcount(a[j])+popcount(b[j]));
    f<<" 37\n";
}
int main(int argc,char**argv){
 assert(argc==3);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 array<int,6>p{0,1,2,3,4,5};vector<Move>actions;
 do{for(int t=0;t<64;t++)actions.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()-1));
 Seeds a,b;a.get(26,actions);b.get(25,actions);
 string base=argv[2];
 ifstream pairs(argv[1],ios::binary);assert(pairs);
 ofstream raw(base+"-exact"),mx(base+"-max"),cores(base+"-core");
 map<Q,array<long,45>>stats;Row pair;
 while(pairs.read((char*)&pair,8)){
    auto[i,j,k,n]=pair;assert(n==26||n==27);
    G x=actions[k].apply(a.data[i]),y=b.data[j];
    Q q;for(int j=0;j<5;j++)q[j]=popcount(x[j])+popcount(y[j]);
    sort(q.begin(),q.end());
    auto &s=stats[q];s[n-26]++;
    exact.clear();maximal.clear();
    check(graph(x),graph(y),n);
    assert(!exact.empty()&&!maximal.empty());
    W core=~0ull;
    for(W z:exact){core&=z;print(raw,x,y,z);s[2]++;}
    for(W z:maximal){int sz=popcount(z);print(mx,x,y,z);s[sz-34]++;}
    print(cores,x,y,core);s[5+popcount(core)]++;
    if(n==26)assert(!core);
 }
 assert(pairs.eof()&&raw&&mx&&cores);
 for(auto [q,r]:stats){for(int v:q)cout<<v<<" ";for(long x:r)cout<<x<<" ";cout<<"\n";}
}
