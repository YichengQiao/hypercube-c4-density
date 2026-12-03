using U=unsigned;
struct Task{U m[6];int l,r,id,k;};
template<int i>__device__ U warp(U x){
 if constexpr(i==5)return x;
 else {const U a=1<<i,lo=0xffffffffu/(1+(1u<<a));return ((x&lo)<<a)|((x>>a)&lo);}
}
template<int i>__device__ void take(U*q,U&u,U&v){U z=q[i]&u&warp<i>(v);u^=z;v^=warp<i>(z);}
template<int...i>__device__ bool bad(U*q,int k){U u=~0u,v=~0u;(take<i>(q,u,v),...);return 32-__popc(u)>k;}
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
    U v=atomicAdd(hist,1u);
    if(v<cap){out[2*v]=idx;out[2*v+1]=j;}
 }
}
