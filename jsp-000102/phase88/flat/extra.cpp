using V=uint64_t;
V unit(int k){return V(1)<<(8*k);}
constexpr V ones=0x0001010101010101;
V price(int f){return unit(f/2048)+unit(f/256%8);}
int squareOf[1024][1024]={};
int main(int ac,char**av){
 geometry();weight=atoi(av[2]);long tried=0,good=0;
 int high[9],w[15];
 vector<int>E;
 for(int e:all_edges)if(endv(e)<128){
   E.push_back(e);
   for(int j=0;j<18;j++)squareOf[e][neighbors[e][j]]=squares[e][j/3];
 }
 // 0 is not the index of a square (its two axes would both be zero).
 vector<int>sub;
 for(int k=0;k<512;k++)if(pc(k)==4)sub.push_back(k);
 int parity[16384]={},used[1024]={};
 while(cin>>high[0]){
  for(int i=1;i<9;i++)cin>>high[i];
  int forced=0;
  V highPrice=0;
  for(int j=0;j<9;j++){
    int e=high[j];w[j]=1024+e;used[e]=1;highPrice+=unit(e%8);
    for(int d=0;d<6;d++)parity[squares[e][d]]|=1<<j;
  }
  for(int j=0;j<9;j++){
    bool lost=false;
    for(int d=0;d<6;d++){
      int f=squares[high[j]][d],h=parity[f];
      if(pc(h)%2==0)lost=true;
      else if(countr_zero(unsigned(h))==j) highPrice+=price(f);
    }
    if(!lost)forced|=1<<j;
  }
  for(int k:sub){
    if(forced&~k)continue;
    int num=9,g=0,hits[1024]={},positive[73]={},n=0;
    V impact[1024],raw=highPrice;
    for(int j=0;j<9;j++)if((k>>j)&1){
      int e=high[j];
      w[num++]=e;raw-=unit(e%8);
      for(int d=0;d<6;d++){
        int f=squares[e][d],h=parity[f]&k;
        if(pc(h)%2==0||countr_zero(unsigned(h))!=j)continue;
        ++g;raw+=price(f);
        for(int c=3*d;c<3*d+3;c++){
          int a=neighbors[e][c];if(used[a])continue;
          if(!hits[a]){
            positive[n++]=a;impact[a]=ones+6*unit(a%8);
          }
          hits[a]++;impact[a]-=2*price(f);
        }
      }
    }
    int want=(g+12-weight)/2;
    if(want<1)continue;
    auto test=[&](int a,int b,int f){
       int h=f?(pc(parity[f]&k)%2?-1:1):0;
       if(h+hits[a]+hits[b]!=want || h+hits[b]<=0 || h+hits[a]<=0)return;
       ++tried;
       V q=raw+ (hits[a]?impact[a]:ones+6*unit(a%8))
            + (hits[b]?impact[b]:ones+6*unit(b%8));
       if(f)q-=2*h*price(f);
       // Numeric byte q_i is the number of defective squares through i.
       if((q+121*ones & 128*ones) != 128*ones)return;
       ++good;w[13]=a;w[14]=b;
       inspect(w);
    };
    for(int j=0;j<n;j++){
      int a=positive[j];
      if(2*hits[a]+1<want)continue;
      for(int l=0;l<n;l++){
        int b=positive[l];if(hits[b]>hits[a]||(hits[b]==hits[a]&&b<=a))continue;
        test(a,b,squareOf[a][b]);
      }
      if(want==1+hits[a]) for(int c=0;c<18;c++){
        int b=neighbors[a][c];if(!used[b]&&!hits[b])test(a,b,squares[a][c/3]);
      }
    }
    if(want==1)for(int a:E)if(!hits[a]&&!used[a])for(int c=0;c<18;c++){
      int b=neighbors[a][c];if(a<b&&!hits[b]&&!used[b])test(a,b,squares[a][c/3]);
    }
  }
  for(int e:high){
    used[e]=0;
    for(int d=0;d<6;d++)parity[squares[e][d]]=0;
  }
 }
 cerr<<tried<<" "<<good<<" "<<N<<" "<<G<<" "<<signatures.size()<<endl;
}
