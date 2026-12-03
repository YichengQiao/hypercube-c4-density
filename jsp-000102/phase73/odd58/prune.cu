using U=unsigned;
struct Task{U m[6];int l,r,id,k;};
template<int i>__device__ U warp(U x){
 if constexpr(i==5)return x;
 else {const U a=1<<i,lo=0xffffffffu/(1+(1u<<a));return ((x&lo)<<a)|((x>>a)&lo);}
}
template<int i>__device__ void take(U*q,U&u,U&v){U z=q[i]&u&warp<i>(v);u^=z;v^=warp<i>(z);}
template<int...i>__device__ bool bad(U*q,int k){U u=~0u,v=~0u;(take<i>(q,u,v),...);return 32-__popc(u)>k;}
template<int d> __device__ void add(U*g,U&m,U&n,U*y){
    y[d]=m&g[d]&warp<d>(n);
    m^=y[d];n^=warp<d>(y[d]);
}
template<int...d> __device__ bool easy(U*g,int limit){
    U m=~0u,n=~0u,y[6];(add<d>(g,m,n,y),...);
    return 32-__popc(m)>limit;
}
template<int d>__device__ void pick(U*g,U&free,U&center,U aim,bool invert){
    U edges=invert?warp<d>(g[d]):g[d];
    U q=(aim^center)&edges&warp<d>(free);
    center|=q;free^=warp<d>(q);
}
// Each matched edge that gains an assigned free neighbor on both ends
// becomes two edges. Greedy choices at one bank are pairwise disjoint.
template<int...d>__device__ bool paths(U*g,int k){
    U f=~0u,t=~0u,p[6];(add<d>(g,f,t,p),...);
    int n=32-__popc(f);if(n>k)return true;
    U A=(...|(warp<d>(t)&g[d]));
    U B=(...|warp<d>(f&g[d]));
    U ok=(...|(p[d]&A&warp<d>(B)));
    if(n+__popc(ok)<=k)return false;
    if(n==k)return true;
    U a=0,b=0;
    (pick<d>(g,t,a,ok,false),...);
    U need=(...|warp<d>(p[d]&a));
    (pick<d>(g,f,b,need,true),...);
    return n+__popc(b)>k;
}
extern "C" __global__ void prune(U*bank,Task*t,U*chunks,U*hist,U*out,int cap,int start){
 int i=start+blockIdx.x,idx=chunks[2*i];
 Task r=t[idx];
 U k=r.k;
 int b=chunks[2*i+1];
 for(int j=b+threadIdx.x;j<r.r&&j<b+2048;j+=blockDim.x){
    U q[6];
    #pragma unroll
    for(int a=0;a<6;a++)q[a]=r.m[a]&bank[j+a*3375360];
    if(bad<5,1,3,2,0,4>(q,k)||bad<4,0,2,3,1,5>(q,k))continue;
    if(bad<0,2,3,1,4,5>(q,k)||bad<1,4,0,5,3,2>(q,k))continue;
    if(bad<2,0,5,4,1,3>(q,k)||bad<3,5,2,0,4,1>(q,k))continue;
    if(paths<3,1,2,0,5,4>(q,k)||paths<4,5,0,2,1,3>(q,k))continue;
    U v=atomicAdd(hist,1u);
    if(v<cap){out[2*v]=idx;out[2*v+1]=j;}
 }
}
