// Normalize the first sheet by translations and by permutations preserving
// both directional vectors. Retain all placements of the second.
using V6=array<int,6>;
V6 values(G a){V6 x;for(int k=0;k<6;k++)x[k]=popcount(a[k]);return x;}
V6 sorted(V6 x){sort(x.begin(),x.end());return x;}
int main(int ac,char**av){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 V6 p{0,1,2,3,4,5};vector<Move> sh;
 for(int i=0;i<64;i++)sh.emplace_back(p,i);
 vector<Move>perms;
 do{perms.emplace_back(p,0);}while(next_permutation(p.begin(),p.end()));
 int n;cin>>n;vector<G>atlas(n);for(auto&g:atlas)for(U&w:g)cin>>w;
 auto all=[&](V6 q,bool full,V6 r){
  set<G>z;
  vector<Move>stab;
  for(auto&m:perms){bool ok=true;
      for(int i=0;i<6;i++)if(q[i]!=q[m.p[i]]||r[i]!=r[m.p[i]])ok=false;
      if(ok)stab.push_back(m);
  }
  for(auto a:atlas){
     if(sorted(values(a))!=sorted(q))continue;
     for(auto&m:perms){
         auto x=m.apply(a);if(values(x)!=q)continue;
         if(full){for(auto&t:sh)z.insert(t.apply(x));}
         else{
             G y=x;
             for(auto&s:stab){auto w=s.apply(x);for(auto&t:sh)y=min(y,t.apply(w));}
             z.insert(y);
         }
     }
  }return z;
 };
 int id;while(cin>>id){
  V6 u,v;int U0,U1;for(int&x:u)cin>>x;for(int&x:v)cin>>x;cin>>U0>>U1;
  auto a=all(u,false,v),b=all(v,true,u);assert(b.size()==U1);
  array<long,65>nums{};
  for(G A0:a){
    A l=graph(A0);
    for(G B0:b){
       A r=graph(B0);
       for(int i=0;i<32;i++)r[i]&=l[i];
       Match m(r,27);int n=64-m.n;nums[n]++;
       if(ac==2&&n>=37){
         cout.write((char*)&A0,24).write((char*)&B0,24);
       }
    }
  }
  cerr<<id<<" "<<a.size()<<" "<<b.size();
  for(int i=36;i<65;i++)cerr<<" "<<nums[i];cerr<<endl;
 }
}
