// Copy either horizontal shore to obtain a flat word in this
// minimizing direction, optionally after one seven-cube star.
for(int i=0;i<8;i++)if(dir[i]==9){
 int flag=1<<i;
 auto sidepair=[&](int h,int size){
    if(size>=8)h^=1,size=15-size;
    return make_pair(size,h?side[i]:48-side[i]);
 };
 auto early=[&](int h,int size,int misses){
    return misses<3 ||
      (misses==3 && sidepair(h,size)<make_pair(leftsize,weight));
 };
 auto missing=[&](int x,int j){
    int b=(st[x]^st[x^flag])>>j;
    int c=(st[x]^st[x^(1<<j)])>>i;
    return ((b^c)&1)==0;
 };
 int sizes[2]={},misses[2]={};
 for(int e:w)if(e%8!=i){
    int h=!!(e/8&flag);
    sizes[h]++;misses[h]+=missing(e/8,e%8);
 }
 for(int h=0;h<2;h++)if(early(h,sizes[h],misses[h]))return;
 for(int x:sites){
    int h=!!(x&flag),cnt=pc(st[x]&~flag),newsize=sizes[h]+7-2*cnt;
    if(cnt<2 || newsize>12 || misses[h]-cnt>3)continue;
    int m=misses[h];
    for(int j=0;j<8;j++)if(i!=j&&missing(x,j))
       m+=1-2*((st[x]>>j)&1);
    if(early(h,newsize,m))return;
 }
}
