using U=unsigned;
struct Query{U a[6];int k;};
template<int d> __device__ U flip(U b){
 if constexpr(d==5)return b;
 else {
    constexpr U t=1u<<d,mask=~0u/((1u<<t)+1);
    return (b&mask)<<t | (b>>t&mask);
 }
}
template<int d> __device__ void add(U &x,U &y,U g){
   U z=g&~x&~flip<d>(y);
   x|=z;y|=flip<d>(z);
}
template<int...d> __device__ bool fail(U g[],int k){
   U x=0,y=0;
   (add<d>(x,y,g[d]),...);
   return __popc(y)>k;
}
extern "C" __global__ void test(U*bank,Query *q,U*count,U*out,int width,int start,int cap){
    unsigned a=(width+1023u)/1024,b=start+blockIdx.x,r=b/a,base=b%a*1024;
    Query row=q[r];int k=row.k;
    for(int j=base+threadIdx.x;j<width&&j<base+1024;j+=blockDim.x){
        U t[6];
        for(int d=0;d<6;++d)t[d]=bank[width*d+j]&row.a[d];
        if(fail<5,0,1,2,3,4>(t,k)||fail<4,3,2,1,0,5>(t,k)||fail<2,3,5,4,1,0>(t,k)||fail<0,4,5,1,3,2>(t,k))continue;
        if(fail<3,1,4,0,2,5>(t,k)||fail<1,0,5,2,4,3>(t,k)||fail<5,2,1,3,4,0>(t,k)||fail<0,3,4,1,2,5>(t,k))continue;
        U h=atomicAdd(count,1u);
        if(h<cap){out[2*h]=r;out[2*h+1]=j;}
    }
}
