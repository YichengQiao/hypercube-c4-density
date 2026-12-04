// Fix all twelve upper slots. The lower word is a subset of size three.
using U=uint64_t;
constexpr U ones=0x0001010101010101;
U unit(int k){return U(1)<<(8*k);}
U axes(int f){return unit(f/2048)+unit(f/256%8);}
int main(int ac,char**av){
 geometry();
 int a=atoi(av[1]),w[15],m[16384]={};
 long ns=0,raw=0,ok=0;
 while(cin>>w[0]){
    ns++;for(int i=1;i<12;i++)cin>>w[i];
    U p=0, col[12]={};int forced=0,shared[12][12];
    for(int i=0;i<12;i++)for(int d=0;d<6;d++)m[squares[w[i]][d]]|=1<<i;
    for(int i=0;i<12;i++){
       bool lost=false;int e=w[i];
       p+=unit(e%8);
       col[i]=ones+4*unit(e%8);
       for(int j=0;j<i;j++)shared[j][i]=-1;
       for(int d=0;d<6;d++){
          int f=squares[e][d],b=m[f];
          if(pc(b)%2==0)lost=true;
          else if(countr_zero((unsigned)b)==i)p+=axes(f);
          for(int v=b&((1<<i)-1);v;v&=v-1)shared[countr_zero((unsigned)v)][i]=f;
       }
       if(!lost)forced|=1<<i;
    }
    for(int i=0;i<12;i++){
       for(int d=0;d<6;d++)m[squares[w[i]][d]]=0;
       w[i]+=1024;
    }
    for(int i=0;i<10;i++)for(int j=i+1;j<11;j++)for(int k=j+1;k<12;k++){
       if(forced&~((1<<i)|(1<<j)|(1<<k)))continue;
       int x=shared[i][j],y=shared[i][k],z=shared[j][k];
       if(x>=0&&x==y)y=z=-1;
       if(a!=18-2*((x>=0)+(y>=0)+(z>=0)))continue;
       raw++;
       U t=119*ones+p+col[i]+col[j]+col[k];
       for(int f:{x,y,z})if(f>=0)t-=2*axes(f);
       if((t&(128*ones))!=128*ones)continue;
       ok++;
       w[12]=w[i]-1024;w[13]=w[j]-1024;w[14]=w[k]-1024;
       inspect(w);
    }
 }
 cerr<<ns<<" "<<raw<<" "<<ok<<" "<<N<<" "<<G<<" "<<signatures.size()<<endl;
}
