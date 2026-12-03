int main(int ac,char**av){
 int bound=atoi(av[3]);map<Key,Chart>tab;map<Key,vector<Bag>>blocks;
 ifstream src(av[1],ios::binary),f(av[2],ios::binary);vector<G>low;G a;U mass;
 while(src.read((char*)&a,24)){src.read((char*)&mass,4);assert(src);low.push_back(base.push(a));}
 assert(low.size()==2351705&&!src.gcount());
 vector<G>deck;V id={0,1,2,3,4,5},p=id;
 for(int k=0;k<4;k++){
    G a;for(U&u:a)cin>>u;assert(cin);auto s=spectrum(a);auto j=find(s.begin(),s.end(),25)-s.begin();assert(j<6);
    p=id;swap(p[j],p[5]);G b=raw(Move(p,0).push(a));p=id;
    do{for(int t=0;t<64;t++)deck.push_back(Move(p,t).push(b));}while(next_permutation(p.begin(),p.end()-1));
 }
 int ix,j;long pairs=0,wide=0,very=0,extra=0,singles=0;
 while(f.read((char*)&ix,4)){
    f.read((char*)&j,4);assert(f&&low.size()>ix&&deck.size()>j);
    G l=low[ix],u=deck[j],c=joint(l,u);Visit v(l,u);W open=Graph(c).exposed(~0ull);
    int e=popcount(open);assert(e>=10);
    V q=spectrum(l);for(int i=0;i<5;i++)q[i]+=popcount(u[i]);q[5]=37;
    Key key={v.holes,q};auto &chart=tab.try_emplace(key,key).first->second;
    auto &vec=blocks[{chart.holes,chart.q}];
    vector<W> options;pairs++;
    if(e==10)options.push_back(force(c,open));
    else if(e<=14){options=forests(c,5);if(e==12)wide++;else very++;}
    else{options.push_back(0);extra++;}
    for(W J:options){
      v.mat[0][5]=v.mat[1][5]=0;
      for(W z=J;z;z&=z-1){
        int k=countr_zero(z),x=k&31;int side=1^(k>>5)^(popcount(U(x))&1);v.mat[side][5]|=1u<<x;
      }
      vec.push_back({chart.apply(v.mat),1});
    }
 }
 assert(!f.gcount());long out=0,all=0,sumcost=0;
 for(auto &[key,v]:blocks){
    result.clear();solve(v.begin(),v.end(),bound);long sum=0;
    for(auto r:result){
        sum+=r.n;out++;sumcost+=cost(r.w);singles+=r.n==1;
        cout<<key.first;for(auto u:r.w)cout<<" "<<u;for(auto i:key.second)cout<<" "<<i;cout<<"\n";
    }
    assert(sum==v.size());all+=sum;
 }
 assert(all==pairs+2*wide+9*very);
 cerr<<pairs<<" "<<wide<<" "<<very<<" "<<extra<<" "<<blocks.size()<<" "<<all<<" "<<out<<" "<<singles<<" "<<sumcost<<endl;
}
