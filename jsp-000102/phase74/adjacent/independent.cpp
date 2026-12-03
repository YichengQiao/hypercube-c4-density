struct Alt{
 vector<Word>words;
 vector<int>edges,n;
 int bound=0;
 Alt(Physical&phy,Layer a){
    auto edits=phy.census(a);
    set<Edit>expected;
    Data normal(a);for(auto c:normal.entries)expected.emplace(c.x,c.y,c.z,c.w,c.e);
    assert(edits==expected);
    for(auto [g,centres]:phy.combine(a,edits)){
       Word q{};int count=0;
       for(auto [x,y]:phy.edge)if(g[x]&(x^y)){
          q[low(x^y)]|=1ull<<((par(x)?y:x)/2);count++;
       }
       words.push_back(q);edges.push_back(count);n.push_back(centres);
       bound=max(bound,count+centres);
    }
    Family f(a);assert(f.v.size()==words.size()&&f.credit==bound);
 }
};
int main(){
 int n;cin>>n;Physical phy;vector<Alt>db;
 while(n--){
   Layer g{};Word q{};
   for(int d=0;d<7;d++){
       cin>>q[d];
       for(W t=q[d];t;t&=t-1){
           int x=site(low(t));g[x]|=1<<d;g[x^(1<<d)]|=1<<d;
       }
   }
   db.emplace_back(phy,g);
 }
 assert(cin&&db.size()==48);
 long total=0,bfs=0,cases=0,variants=0,alt=0;
 for(int i=0;i<48;i++){
   auto&A=db[i];int p[7]={0,1,2,3,4,5,6};
   do{
      int perm[128]={};for(int x=1;x<128;x++)perm[x]=perm[x&(x-1)]|(1<<p[low(x)]);
      auto place=[&](Word w,int t){
         Word h{};
         for(int d=0;d<7;d++)for(W u=w[d];u;u&=u-1){
            int y=perm[site(low(u))]^t;
            if(par(y))y^=1<<p[d];
            h[p[d]]|=1ull<<(y/2);
         }
         return h;
      };
      Word h=place(A.words[0],0);
      for(int k=0;k<128;k++){
         if(k)for(int d=0;d<7;d++)h[d]=roll(roll(h[d],d),low(k));
         for(int j=i;j<48;j++){
            total++;auto&B=db[j];int need=A.bound+B.bound+128-682;
            if(collect<1,5,6,0,3,2,4>(h,B.words[0])>=need)continue;
            if(collect<4,3,2,1,0,6,5>(h,B.words[0])>=need)continue;
            int t=k^(k>>1);
            assert(h==place(A.words[0],t));bfs++;
            int r=check(h,B.words[0],need);
            if(r>=need)continue;
            cases++;
            for(int a=0;a<int(A.words.size());a++){
              Word x=place(A.words[a],t);
              for(int b=0;b<int(B.words.size());b++){
                 // No variant-specific base rank test.
                 variants++;int threshold=A.edges[a]+B.edges[b]+128-682;
                 auto y=B.words[b];
                 if(collect<1,5,6,0,3,2,4>(x,y)>=threshold)continue;
                 if(collect<4,3,2,1,0,6,5>(x,y)>=threshold)continue;
                 alt++;
                 assert(check(x,y,threshold)>=threshold);
              }
            }
         }
      }
   }while(next_permutation(p,p+7));
 }
 cout<<total<<" "<<bfs<<" "<<cases<<" "<<variants<<" "<<alt<<endl;
}
