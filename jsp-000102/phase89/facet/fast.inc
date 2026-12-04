U gate[6][4][256],blocks[6];
void init(){
    for(int j=0;j<6;j++){
        for(int t=0;t<32;t++){
            int x=site(t,j,popcount(U(t))%2);
            for(int m=0;m<256;m++)if(m>>(t%8)&1)gate[j][t/8][m]|=1u<<(x%32);
            if(!(t>>j&1))blocks[j]|=1u<<t;
        }
    }
}
inline U image(U m,int j){
 auto&v=gate[j];
 return v[0][m&255]|v[1][m>>8&255]|v[2][m>>16&255]|v[3][m>>24];
}
inline U flip(U v,int j){
 int h=32&(1<<j)?0:(1<<j);
 return ((v&blocks[j])<<h)|((v&~blocks[j])>>h);
}
inline bool fails(const Cube&g,const Cube&z,int hi){
 Cube r{};
 for(int i=0;i<6;i++)r[i]=image(g[i]&z[i],i);
 for(int k=0;k<6;k++){
   U a=0,b=0;
   for(int i=0;i<6;i++){
      int p=(k+i)%6;
      U t=r[p]&~a&~flip(b,p);
      a|=t;b|=flip(t,p);
   }
   if(popcount(a)>hi)return true;
 }
 return false;
}
