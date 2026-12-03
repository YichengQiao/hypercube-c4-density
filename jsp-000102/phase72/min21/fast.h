template<int d> uint32_t flip(uint32_t w){
 if constexpr(!d)return w;
 else {constexpr int s=1<<(d-1);constexpr unsigned mask=65535/((1<<s)+1);return ((w&mask)<<s)|((w>>s)&mask);}
}
template<int i>void part(uint32_t &x,uint32_t &y,uint32_t m){
 auto r=m&~x&~flip<i>(y);x|=r;y|=flip<i>(r);
}
inline bool lower(const Five&g,const Five&h){
 uint32_t a[5],x=0,y=0;
 for(int i=0;i<5;i++)a[i]=g.pack[i]&h.pack[i];
 #define M(i) part<i>(x,y,a[i])
 M(0);M(1);M(2);M(3);M(4);if(std::popcount(x)>11)return true;
 x=y=0;M(4);M(3);M(2);M(1);M(0);return std::popcount(x)>11;
 #undef M
}
