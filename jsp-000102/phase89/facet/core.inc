int surcharge(Cube const&a,Cube const&e,int d){
    int n=6-d;
    int k=0,S=0,J=0,M=0;
    for(int i=0;i<6;i++){
       if(popcount(~e[i])!=1<<(n-1))continue;
       int g=int(goal[i])-popcount(a[i]),u=popcount(farWords[i]&~e[i]);
       k++;S+=g;J+=u;M=max(M,g+u-(1<<(n-1)));
    }
    assert(k==n);
    if(S>(n==4?24:9))return 99;
    if(n==4){
       int r=0;
       while(r<=16&&S+J>min({32+4*r,40+r-r%2,48}))r++;
       return max(r,M);
    }
    return max({M,(S+J-12+2)/3,S+J-16});
 }
