map<pair<W,E>,int> result;
void emit(W h,E v){
 unsigned t=0;
 for(int i=0;i<6;i++)if(popcount(h&Q::sub[i][1])>6)t|=1<<i;
 array<unsigned,6> color{};
 array<int,13> points{};int n=0;
 for(W r=h;r;r&=r-1){
     auto x=countr_zero(r)^t;points[n++]=x;
     for(unsigned b=x;b;b&=b-1)color[countr_zero(b)]+=1u<<(4*popcount(x));
 }
 assert(n==13);
 E p{0,1,2,3,4,5},start{};
 stable_sort(p.begin(),p.end(),[&](int i,int j){return color[i]<color[j];});
 for(int j=1;j<6;j++)start[j]=color[p[j]]==color[p[j-1]]?start[j-1]:j;
 pair<W,E> best{~W(0),{}};
 while(true){
     W k=0;E q;
     for(int j=0;j<6;j++)q[j]=v[p[j]];
     for(int x:points){
         int y=0;for(int j=0;j<6;j++)y|=(x>>p[j]&1)<<j;
         k|=1ull<<y;
     }
     best=min(best,make_pair(k,q));
     int i=5;
     while(i>=0&&!next_permutation(p.begin()+start[i],p.begin()+i+1))i=start[i]-1;
     if(i<0)break;
 }
 result[best]++;
}
