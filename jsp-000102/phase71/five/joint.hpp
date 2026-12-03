struct Guard {
 H6 b,c;
 S e;
 int vb,vc;
 M holes;
 int explored=0,limit=1;
 int feasible(H6 g,H6 a){
   if(++explored>limit)return 1;
   while(1){
    H6 old=g,last=a;
    // Intersection matchings
    for(int i:{0,1}){
      auto& h=i?b:c;int k=i?vb:vc;H6 cut=multi(g,h);int v=augment(cut);
      if(v>k)return 0;
      if(v<k)continue;
      for(int d=0;d<5;d++)for(Q left=h[d]&a[d]&~g[d];left;left&=left-1){
        Q bit=left&-left;cut[d]^=bit;
        if(augment(cut)>k)a[d]^=bit;
        cut[d]^=bit;
      }
    }
    // square constraint
    for(int d=0;d<5;d++)for(int j=0;j<6;j++)if(j!=d){
      Q side=g[j]&(g[j]>>(1<<d));
      a[d]&=~((side&(g[d]>>(1<<j)))|((side&g[d])<<(1<<j)));
    }
    for(int d=0;d<5;d++){
      if(g[d]&~a[d])return 0;
      M avoid=~(holes|(holes>>(1<<d)));
      M doubled=a[d]&(a[d]>>32)&avoid;
      int top=__builtin_popcountll(a[d])-N(doubled);
      if(top<e[d])return 0;
      if(top==e[d])g[d]|=a[d]&~(Q(doubled)*0x100000001ull);
    }
    if(g==old&&a==last)break;
   }
   if(explored>=limit)return 1;
   for(int j=0;j<5;j++)if(Q v=a[j]^g[j]){
     Q bit=v&-v;
     g[j]|=bit;
     if(feasible(g,a))return 1;
     g[j]^=bit;a[j]^=bit;
     return feasible(g,a);
   }
   return 1;
 }
 int run(H6 g){G z;z.fill(65535);return feasible(g,six(z,z,~holes));}
};
