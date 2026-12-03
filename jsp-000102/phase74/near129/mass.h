// Physical 55-sheet automorphism count. Earlier code count53 handles 53,54 roots.
int aut5(Graph<5> g){
    int p[5]={0,1,2,3,4},r=0;
    do {
       bool ok=true;for(int i=0;i<5;i++)if(popcount(g[i])!=popcount(g[p[i]]))ok=false;
       if(!ok)continue;
       int y[32]={};for(int x=1;x<32;x++)y[x]=y[x&(x-1)]|(1<<p[countr_zero(unsigned(x))]);
       for(int t=0;t<32;t++){
         bool same=true;
         for(int x=0;x<32&&same;x++)for(int i=0;i<5;i++)
           if(mark<5>(g,x,i)!=mark<5>(g,t^y[x],p[i])){same=false;break;}
         r+=same;
       }
    }while(next_permutation(p,p+5));
    assert(r>0);return r;
}
int main(){
   load();Graph<6> g;
   array<int,4> tally{};
   while(cin>>g[0]){
       for(int i=1;i<6;i++)cin>>g[i];
       int orbit,freq;cin>>orbit>>freq;
       assert(orbit>0&&46080%orbit==0&&freq>0);
       assert(size<6>(g)==129);
       int lo=32,hi=0;for(auto v:g){lo=min(lo,popcount(v));hi=max(hi,popcount(v));}
       assert(hi==26&&lo>=19&&lo<=20);
       for(int i=0;i<6;i++)for(int j=0;j<i;j++)for(int x=0;x<64;x++)if(!(x&((1<<i)|(1<<j))))
           assert(!(mark<6>(g,x,i)&&mark<6>(g,x,j)&&mark<6>(g,x+(1<<i),j)&&mark<6>(g,x+(1<<j),i)));
       array<int,4> m{};
       for(int i=0;i<6;i++)if(popcount(g[i])==lo)for(int s=0;s<2;s++){
           Graph<5> t=shrink<6>(g,i,s);int k=size<5>(t);
           if(k*2>129-lo)continue;
           int id=k==53?0:k==54?1+(lo==19):3;
           assert(k>=53&&k<=55);
           m[id]+=k==55?aut5(t):count53(t);
       }
       int aut=46080/orbit;
       assert(accumulate(m.begin(),m.end(),0)==freq*aut);
       for(int i=0;i<4;i++){assert(m[i]%aut==0);tally[i]+=m[i]/aut;}
   }
   for(auto n:tally)cout<<n<<" ";cout<<"\n";
}
