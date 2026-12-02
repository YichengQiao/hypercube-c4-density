// The build helper includes the frozen five-direction integer-pricing kernel above this file.
std::unordered_map<Word,Word> canon;
std::vector<WordMap> sym;
Word canonical(Word v){
    auto r=norm(v);auto it=canon.find(r);if(it!=canon.end())return it->second;
    std::array<Word,120> images;int j=0;Word best=~Word(0);
    for(const auto& perm:sym){Word m=norm(perm(r));images[j++]=m;best=std::min(best,m);}
    for(auto m:images)canon.emplace(m,best);
    return best;
}
int main(){
 for(int t=0;t<32;t++){array<int,32>a;for(int x=0;x<32;x++)a[x]=x^t;tr[t].setup(a);}
 array<int,5> p{0,1,2,3,4};do{
     array<int,32> a{};
     for(int x=1;x<32;x++)a[x]=a[x&(x-1)]|(1<<p[countr_zero(unsigned(x))]);
     WordMap m;m.setup(a);sym.push_back(m);
 }while(next_permutation(p.begin(),p.end()));
 for(unsigned a=1;a<32;a++)for(unsigned off=0;off<32;off++)if(!(a&off)){
    Word c=0;for(unsigned v=0;v<32;v++)if((v&~a)==off)c|=Word(1)<<v;
    part[a].push_back(c);
 }
 for(int d=1;d<=4;d++){capv[d].resize(1<<(1<<d));for(int& c:capv[d])cin>>c;}
 int count;cin>>count;for(int i=0;i<count;i++){Word v;cin>>v;veto.insert(canonical(v));}
 for(int i;cin>>i;){
    array<int,7> axes;for(auto& d:axes)cin>>d;
    array<int,128> q{};for(int x=1;x<128;x++)q[x]=q[x&(x-1)]^axes[countr_zero(unsigned(x))];
    vector<vector<Lift>> cells;
    for(int a=0;a<128;a++)if(popcount(unsigned(a))==5){
      vector<Lift> row;
      for(int x=0;x<128;x++)if(!(x&a)){vector<int> v;for(int j=0;j<128;j++)if((j&~a)==x)v.push_back(q[j]);row.emplace_back(v);}
      cells.push_back(std::move(row));
    }
    int n;cin>>n;
    for(int j=0;j<n;j++){
      Word m;cin>>m;cout<<"R "<<i<<' '<<m;
      for(auto& line:cells)for(auto& c:line)cout<<' '<<canonical(c.get(m));
      cout<<'\n';
    }
 }
 for(auto r:canon)if(r.first==r.second){
    auto v=r.first;int p=coprice(v);
    cout<<"P "<<v<<' '<<std::min(p,veto.contains(v)?106:112)<<'\n';
 }
}
