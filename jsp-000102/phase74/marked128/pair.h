int main(int ac,char**av){
 using vectorQ=std::array<int,5>;
 assert(Cut::load()==0);
 int n;cin>>n;map<vectorQ,int>types;map<int,vectorQ>meta;
 for(int i=0;i<n;i++){vectorQ q;for(int&u:q)cin>>u;types[q]=i;meta[i]=q;}
 map<pair<U,V>,L> groups;
 ifstream f(av[1],ios::binary);assert(f);
 int ix=0;G raw;U mass;map<int,int>stab;
 while(f.read((char*)&raw,24)){
    f.read((char*)&mass,4);assert(f&&mass&&7680%mass==0);if(mass<7680)stab[ix]=7680/mass;
    G low=base.push(raw);groups[{~low[5],spectrum(low)}].push_back({low,ix++});
 }
 assert(ix==2351705&&!f.gcount());
 vector<G> deck;vector<Move>actions;V id={0,1,2,3,4,5},p=id;
 do{for(int t=0;t<64;t++)actions.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()-1));
 cin>>n;assert(n==4);map<pair<U,V>,vector<int>> uppers;
 for(int k=0;k<n;k++){
    G a;for(U&u:a)cin>>u;auto s=spectrum(a);auto j=find(s.begin(),s.end(),25)-s.begin();assert(j<6);
    p=id;swap(p[j],p[5]);G b=::raw(Move(p,0).push(a));
    for(auto&m:actions){
        G hi=m.push(b);uppers[{~hi[5],spectrum(hi)}].push_back(deck.size());deck.push_back(hi);
    }
 }
 assert(set<G>(deck.begin(),deck.end()).size()==30720);
 int step=atoi(av[2]);int sector=atoi(av[3]);
 map<int,array<long,9>>tot;
 ofstream file(av[4],ios::binary);assert(file);
 long sets=0;
 for(auto&[label,low]:groups){
   auto [ml,v]=label;map<U,Cut::Rate> cache;
   tree.clear();Pair run{low};vector<Block>b;
   for(auto&[label2,list]:uppers){
      auto [mh,y]=label2;vectorQ q;for(int i=0;i<5;i++)q[i]=v[i]+y[i];
      vectorQ z=q;sort(z.begin(),z.end());if(!types.count(z))continue;
      int c=types.at(z);if(sector>=0&&sector!=c)continue;
      auto&s=tot[c];s[0]+=low.size()*list.size();
      auto &C=cache.try_emplace(mh,W(ml)|(W(mh)<<32)).first->second;
      if(C.ok(q,true)!=3)continue;
      for(auto j:list){
         if(sets++%step)continue;
         if(tree.empty())make(low,0,low.size());
         auto hi=deck[j];s[1]+=low.size();run.high=hi;run.fit.clear();
         auto a=run.exact+run.tested;run.walk(0);
         s[2]+=run.exact+run.tested-a;
         if(run.fit.empty())continue;
         s[3]+=run.fit.size();b.clear();
         for(auto r:run.fit){
            s[4]+=!r.w;int key=low[r.pos].ix;
            unsigned m=stab.count(key)?7680/stab[key]:7680;
            s[5]+=m;s[6]+=(!r.w)*long(m);
            if(atoi(av[5]))add(b,low[r.pos].g,r.w,150,0);
            file.write((char*)&key,4).write((char*)&j,4);
         }
         s[7]+=b.size();for(auto r:b)s[8]+=!r.keep;
      }
   }
   Cut::cache.clear();
 }
 for(auto [q,v]:tot){cout<<q;for(auto u:v)cout<<" "<<u;cout<<endl;}
 cerr<<"sets "<<sets<<" "<<groups.size()<<" "<<uppers.size()<<endl;
}
