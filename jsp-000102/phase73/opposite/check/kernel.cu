using U=unsigned;
struct Query{U a[6];int limit;};
template<int d> __device__ U toggle(U x){
 if constexpr(!d)return x;
 else {constexpr int s=1<<(d-1);constexpr U mask=~U(0)/((1u<<s)+1);
       return ((x&mask)<<s)|((x>>s)&mask);}
}
template<int d> __device__ void add(U*g,U&m,U&n,U*y){
    y[d]=m&g[d]&toggle<d>(n);
    m^=y[d];n^=toggle<d>(y[d]);
}
template<int...d> __device__ bool easy(U*g,int limit){
    U m=~0u,n=~0u,y[6];(add<d>(g,m,n,y),...);
    return 32-__popc(m)>limit;
}
template<int d>__device__ void pick(U*g,U&free,U&center,U aim,bool invert){
    U edges=invert?toggle<d>(g[d]):g[d];
    U q=(aim^center)&edges&toggle<d>(free);
    center|=q;free^=toggle<d>(q);
}
// Each matched edge that gains an assigned free neighbor on both ends
// becomes two edges. Greedy choices at one bank are pairwise disjoint.
template<int...d>__device__ bool paths(U*g,int k){
    U f=~0u,t=~0u,p[6];(add<d>(g,f,t,p),...);
    int n=32-__popc(f);if(n>k)return true;
    U A=(...|(toggle<d>(t)&g[d]));
    U B=(...|toggle<d>(f&g[d]));
    U ok=(...|(p[d]&A&toggle<d>(B)));
    if(n+__popc(ok)<=k)return false;
    if(n==k)return true;
    U a=0,b=0;
    (pick<d>(g,t,a,ok,false),...);
    U need=(...|toggle<d>(p[d]&a));
    (pick<d>(g,f,b,need,true),...);
    return n+__popc(b)>k;
}
extern "C" __global__ void test(U *bank,Query *jobs,U *count,U *out,int width,int start,int cap){
    int blocks=(width+1023)/1024;
    int b=start+blockIdx.x,j=b/blocks;
    Query q=jobs[j];
    int lo=(b%blocks)*1024;
    for(int i=lo+threadIdx.x;i<lo+1024&&i<width;i+=blockDim.x){
       U g[6];
       #pragma unroll
       for(int a=0;a<6;a++)g[a]=bank[a*width+i]&q.a[a];
       int k=q.limit;
       if(easy<0,3,5,1,4,2>(g,k)||easy<2,4,1,5,3,0>(g,k))continue;
       if(easy<5,2,4,0,3,1>(g,k)||easy<1,3,0,4,2,5>(g,k))continue;
       if(paths<3,1,2,0,5,4>(g,k)||paths<4,5,0,2,1,3>(g,k))continue;
       U z=atomicAdd(count,1u);
       if(z<cap){out[z*2]=j;out[z*2+1]=i;}
    }
}
