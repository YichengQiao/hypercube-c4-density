// Exact physical canonical word for low and high joined by the marked set z.
// An invariant orders base vertices and their neighbors. Ties use full physical words.
using Code=tuple<G,G,W>;
int slot(int x,int i){return (x% (1<<i))|((x>>(i+1))<<i);}
bool on(G u,int x,int d){return (u[d]>>slot(x,d))&1;}
W hashA(W h){h=(h^(h>>27))*0x9e3779b185ebca87ULL;return h^(h>>32);}
Code normalize(G a,G b,W joins){
    W q[64]={},u[64]={};
    for(int k=0;k<64;k++){
        q[k]=joins>>k&1;
        for(int d=0;d<6;d++)q[k]+=hashA((4*popcount(a[d])+2*on(a,k,d)+on(b,k,d))*73+popcount(b[d]));
    }
    for(int k=0;k<64;k++){u[k]=q[k];for(int d=0;d<6;d++)u[k]+=hashA(q[k^(1<<d)]);}
    auto best=*max_element(u,u+64);Code code={};
    for(int root=0;root<64;root++)if(u[root]==best){
       V p={0,1,2,3,4,5};
       do{
          bool ok=true;for(int i=1;i<5;i++)if(u[root^(1<<p[i])]<u[root^(1<<p[i-1])])ok=false;
          if(!ok)continue;
          int img[64];img[0]=root;
          for(int k=1;k<64;k++)img[k]=img[k&(k-1)]^(1<<p[countr_zero(U(k))]);
          G aa={},bb={};W z=0;
          for(int k=0;k<64;k++){
              z|=((joins>>img[k])&1)<<k;
              for(int d=0;d<6;d++)if(!(k>>d&1)){
                 aa[d]|=U(on(a,img[k],p[d]))<<slot(k,d);
                 bb[d]|=U(on(b,img[k],p[d]))<<slot(k,d);
              }
          }
          code=max(code,Code{aa,bb,z});
       }while(next_permutation(p.begin(),p.end()-1));
    }
    return code;
}
using Entry=array<long,4>;
map<V,Entry>stats;set<Code>words;
struct ListJoins:Visit{
   using Visit::Visit;G a,b;W require;bool veto;long all=0,keep=0;
   void save(W selected){
      all++;
      if(veto)return;
      W z=0;for(W t=selected;t;t&=t-1){
         int k=countr_zero(t),x=k&31;
         z|=1ull<<(x+32*(1^(popcount(U(x))&1)^(k>>5)));
      }
      if(require &~z)return;
      keep++;
      assert(words.insert(normalize(a,b,z)).second);
   }
   void dfs(W space,W selected){
      int need=37-popcount(selected);
      if(!need){save(selected);return;}
      W open=core.exposed(space);
      int slack=(popcount(space)+popcount(open))/2-need;
      if(slack<0)return;
      if(open&&!slack){
         W banned=open;for(W t=open;t;t&=t-1)banned|=adj[countr_zero(t)];
         dfs(space&~banned,selected|open);return;
      }
      int best=-1,d=0;for(W t=space;t;t&=t-1){
         int k=countr_zero(t),u=popcount(adj[k]&space);
         if(u>best)d=k,best=u;
      }
      W z=1ull<<d;
      dfs(space^z,selected);dfs((space^z)&~adj[d],selected|z);
   }
};
G possible(G z){
 G ban=z;
 for(int d=0;d<5;d++)for(int k=0;k<6;k++)if(k!=d)
    for(U r=~ban[d];r;r&=r-1){
      int t=countr_zero(r),x=odd(d,t);
      if(on(z,x,k)&&on(z,x^(1<<d),k)&&on(z,x^(1<<k),d))ban[d]|=1u<<t;
    }
 G out={};for(int d=0;d<5;d++)out[d]=~ban[d];return out;
}
int main(int ac,char**av){
 ifstream src(av[1],ios::binary);vector<G>ls(421);src.seekg(-421*24,ios::end);auto stop=src.tellg();
 src.read((char*)ls.data(),421*24);assert(src);src.seekg(0);
 vector<uint16_t>sub;
 for(G u:ls)assert(possible(raw(u))==G{});
 G prev={},b={},can={};W need;
 while(src.tellg()!=stop){
   G hi,lo;W keep;uint16_t len;
   src.read((char*)&hi,24).read((char*)&lo,24).read((char*)&keep,8).read((char*)&len,2);
   assert(src&&len>0);sub.resize(len);src.read((char*)sub.data(),2*len);assert(src);
   if(hi!=prev){
      b=raw(hi);can=possible(b);need=0;
      for(int d=0;d<5;d++)for(U v=can[d];v;v&=v-1){
         int x=odd(d,countr_zero(v));need|=(1ull<<x)|(1ull<<(x^(1<<d)));
      }
      prev=hi;
   }
   for(int ix:sub){
       ListJoins run(ls[ix],hi);run.a=raw(ls[ix]);run.b=b;
       run.require=need;run.veto=joint(can,run.a)!=can;
       run.dfs(~0ull,0);
       V q=spectrum(ls[ix]);for(int i=0;i<5;i++)q[i]+=popcount(hi[i]);q[5]=37;
       auto &s=stats[ordered(q)];s[0]++;s[1]+=run.all;s[2]+=run.keep>0;s[3]+=run.keep;
   }
 }
 for(auto [q,s]:stats){for(auto k:q)cout<<k<<" ";for(auto k:s)cout<<k<<" ";cout<<endl;}
 W holes;V quota;G g[2];long n=0;
 while(cin>>holes){
    for(auto&a:g)for(auto &w:a)cin>>w;for(int&i:quota)cin>>i;
    assert(cin&&quota[5]==37);
    G a={},b={};a[5]=~U(holes);b[5]=~U(holes>>32);
    for(int d=0;d<5;d++){
       a[d]=(g[0][d]&65535u)|(g[1][d]<<16);
       b[d]=(g[0][d]>>16)|(g[1][d]&0xffff0000u);
       assert(popcount(a[d])+popcount(b[d])==quota[d]);
    }
    W z=g[0][5]|(W(g[1][5])<<32);assert(popcount(z)==37);
    assert(words.erase(normalize(a,b,z))==1);n++;
 }
 assert(cin.eof()&&words.empty()&&n==178114);
}
