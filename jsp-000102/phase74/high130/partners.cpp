#define main old
#include "../both/alternate.cpp"
#undef main
int dir(int i,int v){return (1<<i)>>1;}
G shift(G g,int x){
 G v={};for(int d=0;d<6;d++){
   U mask=(x^(popcount(U(x))&1?(1<<d):0))>>1;U u=g[d];
   for(U a=mask;a;a&=a-1){int k=(a&-a);U m=(~0u)/((1u<<k)+1);
       u=((u&m)<<k)|((u>>k)&m);}
   v[d]=u;
 }return v;
}
struct Hash{
 size_t operator()(const G&g)const{
   W a=0;for(U i:g)a=a*16348791234975ULL+i;
   return a^(a>>32);
 }
};
S quota;
template<int d> U flip(U x){
 if constexpr(!d)return x;
 else{constexpr U k=1<<(d-1);constexpr U mask=(~0u)/((1u<<k)+1);return ((x&mask)<<k)|((x>>k)&mask);}
}
template<int d> void take(const G&g,U&l,U&r){
   U w=g[d]&l&flip<d>(r);l-=w;r-=flip<d>(w);
}
template<int...d> int ranklow(const G&g){
   U l=~0u,r=l;(take<d>(g,l,r),...);return 32-popcount(r);
}
G common(G x,G y){for(int i=0;i<6;i++)x[i]&=y[i];return x;}
bool high(const G&g,int cut){
 return ranklow<5,1,2,3,4,0>(g)>cut||ranklow<4,3,2,1,0,5>(g)>cut||
        ranklow<0,1,3,5,2,4>(g)>cut||ranklow<2,5,4,1,0,3>(g)>cut;
}
#ifndef FINISH
int main(int ac,char**av){
 for(int i=0;i<5;i++)cin>>quota[i];quota[5]=37;assert(cin);
 Data dat(av[1]);std::map<S,vector<int>>ix;
 vector<G>words;unordered_map<G,int,Hash>ids;
 auto comp=[](S s){for(int i=0;i<6;i++)s[i]=85-quota[i]-s[i];return s;};
 for(auto[s,range]:dat.groups)if(dat.groups.count(comp(s))){
    auto&v=ix[s];
    for(int j=range.first;j<range.second;j++){
       auto g=dat.b[j];v.push_back(words.size());assert(ids.emplace(g,words.size()).second);words.push_back(g);
    }
 }
 vector<array<int,64>>act(words.size());vector<bool>placed(words.size());
 for(int i=0;i<int(words.size());i++)if(!placed[i]){
    array<int,64>go;for(int k=0;k<64;k++)go[k]=ids.at(shift(words[i],k));
    for(int k=0;k<64;k++){
       placed[go[k]]=true;
       for(int l=0;l<64;l++)act[go[k]][l]=go[k^l];
    }
 }
 vector<vector<int>>friends(words.size());placed.assign(words.size(),false);
 long tested=0,pass=0,roots=0,checks=0;
 for(auto &[q,list]:ix){
   auto target=comp(q);auto&other=ix.at(target);tested+=list.size()*other.size();
   if(q>target)continue;
   for(int f:list)if(!placed[f]){
       ++roots;vector<int> good;
       for(int h:other){
          ++checks;
          auto g=common(words[f],words[h]);
          if(!high(g,27)&&compute(g,g).count<=27)good.push_back(h);
       }
       for(int t=0;t<64;t++){
           int j=act[f][t];if(placed[j])continue;placed[j]=true;
           for(int h:good){
              int k=act[h][t];friends[j].push_back(k);++pass;
              if(q!=target){friends[k].push_back(j);++pass;}
           }
       }
   }
 }
 vector<int>newid(words.size(),-1);int count=0,mx=0;
 for(int i=0;i<int(words.size());i++)if(!friends[i].empty())newid[i]=count++;
 cout.write((char*)quota.data(),24);cout.write((char*)&count,4);
 for(int i=0;i<int(words.size());i++)if(!friends[i].empty()){
    auto&v=friends[i];sort(v.begin(),v.end());assert(unique(v.begin(),v.end())==v.end());
    for(auto&j:v){j=newid[j];assert(j>=0);}
    int n=v.size();mx=max(mx,n);
    cout.write((char*)words[i].data(),24);cout.write((char*)&n,4);cout.write((char*)v.data(),4*n);
 }
 assert(cout);cerr<<words.size()<<" "<<count<<" "<<tested<<" "<<pass<<" "<<mx<<" "<<roots<<" "<<checks<<endl;
}
#endif
