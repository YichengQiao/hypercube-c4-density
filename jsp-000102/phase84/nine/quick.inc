Profile accel(const V& b){
 static bool p[16384]{};
 Profile z{};
 for(int e:b){
    int a=e%8,base=e/8;
    for(int i=0;i<7;i++)if(i!=a){
       int f=256*(8*min(i,a)+max(i,a))+(base&~(1<<i));
       int diff=p[f]?-1:1; p[f]=!p[f];z[i]+=diff;z[a]+=diff;
    }
 }
 for(int e:b)for(int i=0;i<7;i++)if(i!=e%8)
     p[256*(8*min(i,e%8)+max(i,e%8))+(e/8&~(1<<i))]=false;
 return z;
}
