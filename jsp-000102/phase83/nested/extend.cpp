// inspect(w) sees a genuine 5-overlap 7-cube pair with 55 defects.
int main(int argc,char**argv){
 geometry();
 const int n=atoi(argv[1]),a=atoi(argv[2]),root=atoi(argv[3]);
 const int m=root?n:15-n, final=15-m, need=root?50-a:a;
 Shape seed(m);
 unsigned char parity[16384]={};
 vector<int> list;
 for(int e:all_edges)if(endv(e)<128)list.push_back(e);
 int degree[128]={};int set[1024]={};int w[15];
 while(cin>>seed[0]){
    for(int j=1;j<m;j++)cin>>seed[j];
    for(int j=0;j<m;j++){w[j]=seed[j]+1024;set[seed[j]]=1;}
    auto flip=[&](int e){
      int k=0;
      for(int f:squares[e])if(f/256%8!=7)k+=2*(parity[f]^=1)-1;
      return k;
    };
    // Keep the five common edges in the other face, then all extras outside seed.
    auto rec=[&](auto&&self,int j,int pos,int delta)->void{
        if(abs(delta-need)>6*(final-j))return;
        if(j==final){inspect(w);return;}
        auto add=[&](int e,int next){
            int q=e/8,r=endv(e),limit=root?4:3;
            if(degree[q]>=limit||degree[r]>=limit)return;
            w[m+j]=e;
            degree[q]++;degree[r]++;
            int step=flip(e);
            self(self,j+1,next,delta+step);
            flip(e);degree[q]--;degree[r]--;
        };
        if(j<5)for(int l=pos;l<=m-5+j;l++)add(seed[l],j==4?0:l+1);
        else for(int l=pos;l<=int(list.size())-final+j;l++)if(!set[list[l]])add(list[l],l+1);
    };
    int k=0;for(int e:seed)k+=flip(e);
    for(int e:seed)flip(e);
    if(k+need==50)rec(rec,0,0,0);
    for(int e:seed)set[e]=0;
 }
 cerr<<N<<" "<<G<<" "<<signatures.size()<<endl;
}
