vector<W> maximum(A x,const Match&m){
    // An unmatched vertex is taken. Every matched pair has exactly
    // one endpoint taken. Branch on a pair and force by conflicts.
    assert(m.n==26);
    W links[64]={};int mate[64];
    fill(mate,mate+64,-1);
    for(int i=0;i<32;i++){
       links[i]=W(x[i])<<32;
       for(U u=x[i];u;u&=u-1)links[32+countr_zero(u)]|=1ull<<i;
       if(!(m.Lfree>>i&1)){
          int y=m.to[i]+32;mate[i]=y;mate[y]=i;
       }
    }
    vector<W>out;
    auto go=[&](auto&self,W on,W off,W want)->void{
       while(want){
          int i=countr_zero(want);W bit=1ull<<i;want^=bit;
          if(off&bit)return;
          if(on&bit)continue;
          if(on&links[i])return;
          on|=bit;
          for(W v=links[i]&~off;v;v&=v-1){
             int k=countr_zero(v);if(mate[k]<0)return;
             want|=1ull<<mate[k];
          }
          off|=links[i];
       }
       if(W v=~(on|off)){
          int i=countr_zero(v);assert(mate[i]>=0);
          self(self,on,off,1ull<<i);self(self,on,off,1ull<<mate[i]);
       }else{
          assert(popcount(on)==38);W z=0;
          for(W v=on;v;v&=v-1){
             int i=countr_zero(v);assert(!(links[i]&on));
             z|=1ull<<((i&31)|((popcount(unsigned(i))&1)<<5));
          }
          out.push_back(z);
       }
    };
    go(go,0,0,W(m.Lfree)|(W(m.free)<<32));
    assert(out.size());return out;
}
int main(int argc,char**argv){
   assert(argc==2);int full=atoi(argv[1]);
   ios::sync_with_stdio(false);cin.tie(nullptr);
   array<int,6>p{0,1,2,3,4,5};vector<Move>acts;
   do{for(int t=0;t<64;t++)acts.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()-1));
   for(int side:{0,1}){
       vector<Root> fixed;int n;cin>>n;
       for(int i=0;i<n;i++){
           G g;int w;for(auto&k:g)cin>>k;cin>>w;
           array<int,6>p{0,1,2,3,4,5};int d=0;while(popcount(g[d])!=25+side)d++;
           swap(p[d],p[5]);g=Move(p,0).apply(g);
           fixed.emplace_back(i,g,graph(g));
       }
       Seeds moving;moving.get(26-side,acts);
       long all=0,exp=0,parents=0,solutions=0;
       for(int j=0;j<int(moving.data.size());j++){
           vector<Root>current;set<G>seen;
           for(int k=0;k<7680;k++){
              auto v=acts[k].apply(moving.data[j]);
              if(moving.stab[j].size()>1&&!seen.insert(v).second)continue;
              current.emplace_back(k,v,graph(v));
           }
           for(int off=0;off<int(current.size());off+=256){
             for(auto&a:fixed)for(int z=off;z<min(off+256,int(current.size()));z++){
               auto&b=current[z];all++;
               if(greedy<5,0,1,2,3,4>(a,b)>26 || greedy<4,3,2,1,0,5>(a,b)>26 ||
                  greedy<2,3,0,5,4,1>(a,b)>26 || greedy<1,0,4,2,5,3>(a,b)>26)continue;
               exp++;A x;for(int i=0;i<32;i++)x[i]=a.adj[i]&b.adj[i];
               Match m(x,26);if(m.n>26)continue;assert(m.n==26);parents++;
               for(W u:maximum(x,m)){
                  solutions++;
                  print(cout,side?a.g:b.g,side?b.g:a.g,u);
               }
             }
           }
           if(!full)break;
       }
       cerr<<side<<" "<<all<<" "<<exp<<" "<<parents<<" "<<solutions<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;
   }
}
