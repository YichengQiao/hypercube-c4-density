// Add arm variables to factors without changing the elimination order.
    if(fitted.merit>=0 && atoi(getenv("TWEAK"))>=100){
      using Bits=bitset<256>;using B=vector<Bits>;
      int nv=fitted.order.size(),pos[256],limit=stoi(argv[2]);
      for(int i=0;i<nv;i++)pos[fitted.order[i]]=i;
      auto add=[&](B& g,const auto& vars){
        Bits b;for(int x:vars)b.set(pos[x]);
        for(int i=b._Find_first();i<nv;i=b._Find_first()){b.reset(i);g[i]|=b;}
      };
      auto score=[&](B& g){
        long long cost=0;
        for(int i=0;i<nv;i++){
          Bits b=g[i];if(b.count()>limit)return -1LL;
          cost+=1LL<<b.count();
          for(int j=b._Find_first();j<nv;j=b._Find_first()){b.reset(j);g[j]|=b;}
        }return cost;
      };
      B current(nv);
      for(auto& f:pool)add(current,f.var);
      for(auto [x,S]:fitted.near)if(S.size()>=4){S.insert(x);add(current,S);}
      assert(score(current)>0);
      V order=fitted.order;
      int opt=atoi(getenv("TWEAK"))/100;
      if(opt&1)reverse(order.begin(),order.end());
      if(opt&2)stable_sort(order.begin(),order.end(),[&](int x,int y){return near[x].size()>near[y].size();});
      for(int x:order){
        auto& N=fitted.near[x];int in=0;
        for(int k=0;k<8;k++)in+=active.count(x^(1<<k));
        if(in<4)continue;
        while(int(N.size())<in){
          B best;int choice=-1;long long val=1LL<<60;
          for(int k=0;k<8;k++){
            int y=x^(1<<k);if(!active.count(y)||N.count(y))continue;
            B cand=current;set<int>S=N;S.insert(x);S.insert(y);add(cand,S);
            auto weight=score(cand);
            if(weight<0||weight>180000000||weight>=val)continue;
            choice=y;val=weight;best=move(cand);
          }
          if(choice<0)break;
          N.insert(choice);current=move(best);
        }
      }
    }
