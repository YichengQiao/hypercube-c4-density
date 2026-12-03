// Ordinary edges only. One mask uses all odd vertices, shortened at bit 5.
using B=unsigned;
struct Mask{B a[14];};
template<int d> __device__ B perm(B x){
 if constexpr(d==5)return x;
 else{
    constexpr int k=1<<d;
    constexpr B hi=~((~B(0))/(1u+(1u<<k)));
    return ((x<<k)&hi)|((x&hi)>>k);
 }
}
template<int d> __device__ void extend(B*g,B&s,B&t){
    B z=g[d]&perm<d>(~t)&~s;
    s|=z;t|=perm<d>(z);
}
template<int ...p> __device__ bool price(B*z,int &l,int &r){
 B a=0,b=0,c=0,d=0;
 (extend<p>(z,a,b),...);
 (extend<p>(z+6,c,d),...);
 l=max(l,__popc(b));r=max(r,__popc(d));
 return l+r>43;
}
// Obtain augmentations restricted to the first-direction matching edges.
template<int first,int ...p> __device__ int better(B*z){
    B a=z[first],b=perm<first>(a);
    (extend<p>(z,a,b),...);
    int before=__popc(a);
    B keep=z[first] & ((z[p]&perm<p>(~b))|...);
    B old=~perm<first>(keep),v=old;
    (extend<p>(z,a,v),...);
    B claim=~perm<first>(old^v);
    (extend<p>(z,claim,b),...);
    return __popc(b);
}
template<int ...p> __device__ bool charge(B*z,int &l,int &r){
  l=max(l,better<p...>(z));r=max(r,better<p...>(z+6));
  return l+r>43;
}
extern "C" __global__ void prune(B*far,Mask*near,B*len,B*out,int cap,int start,int count){
 int s=start+blockIdx.x;
 for(int k=threadIdx.x;k<1024;k+=blockDim.x){
    int j=1024*blockIdx.y+k;if(j>=count)return;
    B z[12];
    #pragma unroll
    for(int d=0;d<12;d++)z[d]=near[s].a[d]&far[d*count+j];
    int l=0,r=0;
    if(price<2,3,1,0,4,5>(z,l,r)||price<0,5,4,3,2,1>(z,l,r))continue;
    if(price<5,4,3,2,1,0>(z,l,r)||price<3,0,2,4,1,5>(z,l,r))continue;
    if(price<1,4,5,0,3,2>(z,l,r)||price<4,2,3,1,5,0>(z,l,r))continue;
    if(charge<5,0,3,1,2,4>(z,l,r)||charge<1,4,3,2,0,5>(z,l,r))continue;
    if(charge<0,2,1,4,5,3>(z,l,r)||charge<3,5,4,1,2,0>(z,l,r))continue;
    if(charge<2,0,4,3,1,5>(z,l,r)||charge<4,3,0,1,5,2>(z,l,r))continue;
    B u=atomicAdd(len,1u);if(u<cap){out[u*2]=s;out[u*2+1]=j;}
 }
}
