#define main check_main
#include "check.cpp"
#undef main
#define main orbit_main
#include "orbits.cpp"
#undef main
int main(){
  init();
  for(auto [x,y]:endpoint){
      adj[x][y]=adj[y][x]=edge.size();
      edge.emplace_back(x,y);
  }
  W data[9],last=0;
  vector<Move> G;
  while(cin.read((char*)data,sizeof(data))){
      W h=data[0],aut=data[7],total=data[8];
      assert(total&&aut>=2);
      if(h!=last){last=h;G=stab(h,{});}
      Census obj;assert(obj.count(h,data+1)==total);
      auto base=obj.cnf.size();
      W good=0,order=0;
      for(const auto&a:G){
          bool symmetry=true;
          for(int i=0;i<192;i++)if(obj.trit[i]!=obj.trit[a.slot[i]]){symmetry=false;break;}
          if(!symmetry)continue;
          order++;
          for(int bit=0;bit<2;bit++){
              obj.cnf.resize(base);
              for(int i=0;i<192;i++)if(obj.trit[i]==1){
                  Clause c{};
                  obj.addColor(c,i,0);obj.addColor(c,a.slot[i],1^bit);
                  if(!(c.p&c.n)){obj.cnf.push_back(c);obj.cnf.push_back({c.n,c.p});}
              }
              good+=obj.solve(1,0);
          }
      }
      assert(order==aut&&good%aut==0&&good>=total);
      W n=good/aut;
      cout.write((char*)&n,sizeof(n));
  }
  assert(!cin.gcount());
}
