set<H6> rooms;
for(auto &[a,b,c,d,h,H,u,v]:far){
 if(85-N(u)-N(v)!=40)continue;
 S s=spec(a)+spec(b)+spec(c)+spec(d);
 for(auto &z:s)z=85-z;
 sort(s.begin(),s.end());
 if(s[4]+s[3]+s[2]+max(s[1],40)>168)continue;
 rooms.insert(six(c,d,~h));
}
vector<S> pack;
for(int i=0;i<243;i++){
 int n=i;S s;
 for(auto &z:s){z=19+n%3;n/=3;}
 if(accumulate(s.begin(),s.end(),0)==101)pack.push_back(s);
}
array<long,6> stat={};
for(Q h=31;h<(1ull<<32);){
 Q z=h&-h,x=h+z;M m=h;h=x+(((x^h)/z)>>2);
 auto &a=cut::table(m);
 if(a[31]<101)continue;
 stat[0]++;
 for(auto &s:pack){
  int sc[32]={};bool ok=true;
  for(int i=1;i<32;i++){
   sc[i]=sc[i&(i-1)]+s[__builtin_ctz(i)];
   if(sc[i]>a[i]){ok=false;break;}
  }
  if(!ok)continue;
  auto [w,g]=core(m,s);if(!w)continue;
  H6 F=six(g,g,~m);
  for(auto c:rooms){
    stat[1]++;
    if(greedy(multi(c,F))>25||augment(multi(c,F))>25)continue;
    stat[2]++;
    if(!check(c,c,s,m,39))continue;
    stat[3]++;
    Guard gd{c,c,s,25,25,m};gd.limit=3;
    if(!gd.run(F))continue;
    stat[4]++;
    cout<<"D "<<m;for(auto z:s)cout<<" "<<z;for(auto z:c)cout<<" "<<z;cout<<endl;
  }
 }
}
for(auto x:stat)cerr<<x<<" ";cerr<<endl;
