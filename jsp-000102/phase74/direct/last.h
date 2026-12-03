int main(int ac,char**av){
 int bound=atoi(av[1]);map<Key,Chart>tab;map<Key,vector<Bag>>blocks;
 W h;G g[2];V q;
 while(cin>>h){
    for(auto&a:g)for(auto &w:a)cin>>w;for(int&i:q)cin>>i;
    assert(cin&&q[5]==37);
    Key key={h,q};auto &c=tab.try_emplace(key,key).first->second;
    blocks[{c.holes,c.q}].push_back({c.apply(g),1});
 }
 long n=0,num=0,sumcost=0;
 for(auto &[key,v]:blocks){
    result.clear();solve(v.begin(),v.end(),bound);
    for(auto a:v){
       bool ok=false;for(auto b:result)if(common(a.w,b.w)==b.w){ok=true;break;}
       assert(ok);
    }
    n+=v.size();
    for(auto r:result){
        cout<<key.first;
        for(U u:r.w)cout<<" "<<u;for(int k:key.second)cout<<" "<<k;cout<<"\n";
        num++;sumcost+=cost(r.w);assert(cost(r.w)<=bound);
    }
 }
 cerr<<n<<" -> "<<blocks.size()<<" masks, "<<num<<" boards and "<<sumcost<<" dropped"<<endl;
}
