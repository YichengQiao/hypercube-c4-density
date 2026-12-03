#include <cstdlib>
#include <cstdio>
#include <vector>
#include <charconv>
#include <string>
#include <iostream>
#include <cassert>
using namespace std;
struct Row {int name;vector<int> clause;vector<int> hints;};
int main(int argc,char**argv){
   assert(argc==2);int n=atoi(argv[1]),last=n;
   vector<Row> rows;string line;
   ios_base::sync_with_stdio(false);
   while(getline(cin,line)){
      const char* s=line.data(), *e=line.data()+line.size();
      auto get=[&](){
         int v;auto q=from_chars(s,e,v);
         assert(q.ec==errc());s=q.ptr;
         while(s<e&&(*s==' '||*s=='\r'))s++;
         return v;
      };
      int id=get();if(*s=='d')continue;
      assert(id>last);last=id;
      Row r{id,{},{}};
      while(int v=get())r.clause.push_back(v);
      while(int v=get()){assert(v>0&&v<last);r.hints.push_back(v);}
      assert(s==e);
      rows.push_back(std::move(r));
   }
   assert(rows.size()&&rows.back().clause.empty());
   vector<int> code(last+1,0);code[last]=-1;
   for(auto it=rows.rbegin();it!=rows.rend();it++)
      if(code[it->name])for(int h:it->hints)code[h]=-1;
   int m=0;for(int i=1;i<=n;i++)if(code[i]){code[i]=++m;fprintf(stderr,"%d\n",i);}
   for(auto&r:rows)if(code[r.name]){
      code[r.name]=++m;printf("%d",m);
      for(int v:r.clause)printf(" %d",v);printf(" 0");
      for(int k:r.hints){assert(code[k]>0);printf(" %d",code[k]);}
      puts(" 0");
   }
}
