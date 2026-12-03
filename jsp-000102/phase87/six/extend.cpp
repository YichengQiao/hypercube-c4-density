// Count all unordered five-subsets of the fixed larger word.
int main(int argc,char**argv){
 geometry();int a=atoi(argv[2]);bool quick=atoi(argv[3]);
 int w[15],ds[128]={},use[1024]={},marks[1024]={};
 bool faces[16384]={};long k=0,s=0,balance=0,par=0;
 while(cin>>w[0]){
    for(int j=1;j<9;j++)cin>>w[j];
    int whole=0,used=0;
    for(int j=0;j<9;j++){int e=w[j];use[e]=1;whole^=1<<(e%8);used|=endv(e);w[j]+=1024;}
    int z=pc(used);assert(used==(1<<z)-1);
    auto flip=[&](int e){
      int b=0;
      for(int i=0;i<6;i++){int f=squares[e][i];assert(f/256%8!=7);b+=2*(faces[f]=!faces[f])-1;}
      return b;
    };
    auto rec=[&](auto&&self,int r,int start,int d,int mask)->void{
        if(abs(a-d)>6*(6-r))return;
        if(r==5){
            // The sixth edge cannot be isolated. Its opposite is absent.
            ++k;
            assert(k<2147483647);
            for(int i=9;i<14;i++)for(int j=0;j<18;j++){
                int e=neighbors[w[i]][j],x=e/8,y=endv(e),o=x>>z;
                if(use[e]||ds[x]>=3||ds[y]>=3||marks[e]==k)continue;
                if((o&(o+1))||(e%8>=z&&e%8!=z+pc(o)))continue;
                marks[e]=k;
                int t=0;
                for(int n=0;n<6;n++)t+=faces[squares[e][n]];
                if(d+6-2*t!=a)continue;
                ++s;par+=pc(mask^(1<<(e%8)))==1;w[14]=e;
                if(!quick && t>0)inspect(w);
            }
            return;
        }
        for(int j=start;j<=4+r;j++){
            int e=w[j]-1024,x=e/8,y=endv(e);
            if(ds[x]>=3||ds[y]>=3)continue;
            w[9+r]=e;ds[x]++;ds[y]++;
            self(self,r+1,j+1,d+flip(e),mask^(1<<(e%8)));
            ds[x]--;ds[y]--;flip(e);
        }
    };
    rec(rec,0,0,0,whole);
    for(int j=0;j<9;j++)use[w[j]-1024]=0;
 }
 cerr<<k<<" "<<s<<" "<<par<<" "<<N<<" "<<G<<" "<<signatures.size()<<endl;
}
