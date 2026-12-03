int main(int ac,char**av){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int bound=atoi(av[1]),b=atoi(av[2]);map<Key,Chart> cache;map<Key,vector<Bag>>blocks;map<int,int> hist;
 W h,lh=0,required=0;G g[2];Word last={};V q;int num=0;
 while(cin>>h){
    for(auto&a:g)for(auto &w:a)cin>>w;for(int&i:q)cin>>i;
    assert(cin&&q[5]==38);
    W stated=g[0][5]|(W(g[1][5])<<32);
    g[0][5]=g[1][5]=0;
    Word w;for(int i=0;i<12;i++)w[i]=g[i/6][i%6];
    if(h==lh&&w==last){assert(!(required&~stated));continue;}
    lh=h;last=w;num++;
    G c;for(int i=0;i<5;i++){
       U x=g[0][i],y=g[1][i];c[i]=(x&(x>>16)&65535u)|((y&(y>>16))<<16);
    }
    c[5]=~(U(h)|U(h>>32));c=base.push(c);
    W open=Graph(c).exposed(~0ull);int a=(64+popcount(open))/2;
    assert(a==38||a==39);hist[a]++;
    assert(popcount(stated)==(a==38?38:0));required=0;
    vector<W>opts;
    if(a==38)opts.push_back(force(c,open));
    else if(!b)opts.push_back(0);
    else opts=forests(c,b);
    Key key={h,q};auto &p=cache.try_emplace(key,key).first->second;
    auto&v=blocks[{p.holes,p.q}];
    for(W z:opts){
        g[0][5]=g[1][5]=0;
        for(;z;z&=z-1){
           int k=countr_zero(z),x=k&31; int side=1^(k>>5)^(popcount(U(x))&1); g[side][5]|=1u<<x;
        }
        if(a==38){required=g[0][5]|(W(g[1][5])<<32);assert(!(required&~stated));}
        v.push_back({p.apply(g),1});
    }
 }
 long parents=0,total=0;
 for(auto [a,n]:hist)cerr<<a<<" "<<n<<" ";
 for(auto &[key,v]:blocks){
    result.clear();solve(v.begin(),v.end(),bound);
    for(auto &r:v){
       bool ok=false;
       for(auto &s:result)if(common(s.w,r.w)==s.w){ok=true;break;}
       assert(ok);
    }
    for(auto &x:result){cout<<key.first;for(U u:x.w)cout<<" "<<u;for(int u:key.second)cout<<" "<<u;cout<<"\n";total++;}
    parents+=v.size();
 }
 cerr<<" => "<<num<<" "<<parents<<" "<<total<<"\n";
}
